#!/usr/bin/env python3
"""Measurement harness of a PaperOrchestra lab (stdlib only, Python >= 3.11), with guards that stop a bad run early.

  python3 harness/bench.py run specs/<file>.toml --pilot          short pilot: setup + 1 repetition per bench
  python3 harness/bench.py run specs/<file>.toml [--machine NAME]  full run (needs a passing pilot, see [guard])
  python3 harness/bench.py preflight specs/<file>.toml            only the checks done before a run
  python3 harness/bench.py summary results/<machine>/<EXP>/<file>.csv

A spec is a TOML file:

  [meta]
  exp = "E1"                      # experiment id: results go to results/<machine>/<exp>/
  description = "what this run answers"

  [defaults]                      # any bench key may be set here once
  reps = 10                       # measured repetitions
  warmup = 1                      # extra repetitions first, kept with notes=warmup and ignored by the summary
  timeout_s = 1800

  [guard]                         # safety rules of the run (all optional, defaults shown)
  pilot = true                    # a full run needs a passing pilot of the same spec, commit and machine
  max_hours = 0                   # time budget of the full run; 0 = none. The run stops when it is projected to
                                  # exceed the budget by more than 10 %
  approve_over_hours = 8          # a run whose budget or pilot projection exceeds this needs `approved`
  approved = ""                   # "<who> <date>": the author's go-ahead for a long or paid run
  min_free_gb = 2                 # free disk needed for results/ and $LAB_DATA, checked before and during the run
  fail_fast = 2                   # consecutive failed or invalid repetitions that stop a bench
  max_fail_ratio = 0.25           # failed or invalid share (after 4 repetitions) that stops the whole run
  inputs = ["data/windows.csv"]   # files the run reads: must exist; their SHA-256 goes into meta.json
  inputs_sha256 = { "data/windows.csv" = "<sha256>" }   # optional: refuse to run on any other version

  [[bench]]
  name = "c2_b256_groth16"        # one row group in the results
  params = { batch = 256, backend = "groth16" }   # written as param_<key>; usable as {batch} in commands
  setup = "make keys B={batch}"   # optional, once, before the repetitions
  run = "./prover --batch {batch}" # measured every repetition
  metrics = { prove_ms = 'prove time: ([0-9.]+) ms' }   # regex on stdout, last match -> metric_<name>
  check = 'verified: true'        # optional: stdout of every repetition must match, otherwise it is "invalid"
  cores = "0-7"                   # optional CPU pinning (Linux)
  env = { OMP_NUM_THREADS = "8" } # optional

A repetition is valid only if it exits 0 in time, prints every metric of its bench and matches `check`; otherwise
its row gets status failed, timeout or invalid. Nothing is ever dropped. While the run goes on, the harness keeps
<stamp>.progress.json up to date (the machine agent publishes it every pass, `paper-orchestra lab watch` reads it);
at the end it writes <stamp>.verdict.json (ok or invalid, with the reasons and the state of every bench).
`paper-orchestra lab log` uses only benches that completed with usable repetitions: a run stopped half way keeps
its complete benches and drops the rest. Exit codes: 0 ok, 1 finished but invalid, 3 refused before starting, 5 stopped by a
guard or a signal, 6 pilot not passed.
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import socket
import statistics
import string
import subprocess
import sys
import time
try:  # Python 3.11+; older machines need `pip install tomli`
    import tomllib
except ModuleNotFoundError:  # pragma: no cover - depends on the machine's Python
    try:
        import tomli as tomllib
    except ModuleNotFoundError:
        sys.exit("harness/bench.py needs Python 3.11+ or the tomli package: python3 -m pip install --user tomli")
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXED = ["run_id", "exp", "machine", "bench", "rep", "status", "wall_s", "cpu_s", "peak_rss_mb"]
GUARD = {"pilot": True, "max_hours": 0.0, "approve_over_hours": 8.0, "approved": "", "min_free_gb": 2.0,
         "fail_fast": 2, "max_fail_ratio": 0.25, "inputs": [], "inputs_sha256": {}}
STOP: dict = {"reason": None}


def results_root() -> Path:
    """results/ of the main clone (a job running from a frozen copy of the code still writes here)."""
    return Path(os.environ.get("LAB_RESULTS") or ROOT / "results")


def now_iso() -> str:
    return dt.datetime.now().astimezone().isoformat(timespec="seconds")


def sh(cmd: str) -> str:
    try:
        return subprocess.run(cmd, shell=True, text=True, capture_output=True, timeout=20).stdout.strip()
    except Exception:  # noqa: BLE001
        return ""


def git_info() -> dict:
    commit = sh(f"git -C '{ROOT}' rev-parse HEAD")
    dirty = sh(f"git -C '{ROOT}' status --porcelain --untracked-files=no -- . ':!results' ':!ops'")
    return {"commit": commit, "dirty": bool(dirty), "dirty_files": dirty.splitlines()[:20],
            "branch": sh(f"git -C '{ROOT}' rev-parse --abbrev-ref HEAD"),
            "frozen_copy": os.environ.get("LAB_WORKTREE", "")}


def machine_info(label: str) -> dict:
    cpu = ""
    try:
        for line in open("/proc/cpuinfo", encoding="utf-8"):
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
    except OSError:
        cpu = platform.processor()
    mem = ""
    try:
        for line in open("/proc/meminfo", encoding="utf-8"):
            if line.startswith("MemTotal"):
                mem = f"{int(line.split()[1]) / 1048576:.1f} GB"
    except OSError:
        pass
    gpus = [g.strip() for g in sh("nvidia-smi --query-gpu=name,memory.total,driver_version --format=csv,noheader")
            .splitlines() if g.strip()]
    return {"label": label, "hostname": socket.gethostname(), "platform": platform.platform(),
            "python": platform.python_version(), "cpu_model": cpu, "cpu_count": os.cpu_count(), "memory": mem,
            "gpus": gpus, "governor": sh("cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"),
            "loadavg": sh("cat /proc/loadavg"), "slurm_job": os.environ.get("SLURM_JOB_ID"),
            "lab_run_id": os.environ.get("LAB_RUN_ID")}


def parse_cores(spec: str) -> set:
    cpus = set()
    for part in str(spec).split(","):
        part = part.strip()
        if "-" in part:
            a, b = part.split("-")
            cpus.update(range(int(a), int(b) + 1))
        elif part:
            cpus.add(int(part))
    return cpus


def _on_signal(signum, _frame) -> None:
    STOP["reason"] = f"stopped by signal {signal.Signals(signum).name} (time limit, cancel or shutdown)"


def run_once(cmd: str, env: dict, cores: str | None, timeout: float, log_prefix: Path) -> dict:
    """Run one shell command in its own session; wall time, CPU time and peak RSS of the whole process tree."""
    def pre():
        os.setsid()
        if cores and hasattr(os, "sched_setaffinity"):
            os.sched_setaffinity(0, parse_cores(cores))
    out_f = open(f"{log_prefix}.out", "w", encoding="utf-8")
    err_f = open(f"{log_prefix}.err", "w", encoding="utf-8")
    t0 = time.perf_counter()
    p = subprocess.Popen(["bash", "-c", cmd], cwd=ROOT, env=env, stdout=out_f, stderr=err_f, preexec_fn=pre)
    status, ru = "ok", None
    while True:
        pid, st, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            if os.WIFEXITED(st) and os.WEXITSTATUS(st) != 0 or os.WIFSIGNALED(st):
                status = "failed"
            break
        over = time.perf_counter() - t0 > timeout
        if over or STOP["reason"]:
            try:
                os.killpg(p.pid, signal.SIGTERM)
                time.sleep(5)
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            _, _, ru = os.wait4(p.pid, 0)
            status = "timeout" if over else "aborted"
            break
        time.sleep(0.02)
    wall = time.perf_counter() - t0
    out_f.close()
    err_f.close()
    rss = (ru.ru_maxrss / 1024) if ru else 0.0  # KB on Linux
    if sys.platform == "darwin" and ru:
        rss = ru.ru_maxrss / 1048576
    cpu_s = (ru.ru_utime + ru.ru_stime) if ru else 0.0
    return {"status": status, "wall_s": round(wall, 6), "cpu_s": round(cpu_s, 4), "peak_rss_mb": round(rss, 2)}


def dur(seconds: float) -> str:
    return f"{seconds / 60:.1f} min" if seconds < 3600 else f"{seconds / 3600:.2f} h"


def num(x: str):
    try:
        return float(x)
    except (TypeError, ValueError):
        return x


# ------------------------------------------------------------------------------------------------ spec + checks
def load_spec(path: Path) -> dict:
    raw = path.read_bytes()
    spec = tomllib.loads(raw.decode("utf-8"))
    meta = spec.get("meta", {})
    defaults = spec.get("defaults", {})
    guard = dict(GUARD, **spec.get("guard", {}))
    benches = [dict(defaults, **b) for b in spec.get("bench", [])]
    return {"raw": raw, "sha": hashlib.sha256(raw).hexdigest(), "meta": meta, "exp": meta.get("exp") or path.stem,
            "guard": guard, "benches": benches}


def placeholders(text: str) -> set:
    return {f.split(".")[0].split("[")[0] for _, f, _, _ in string.Formatter().parse(str(text)) if f}


def free_gb(path: Path) -> float:
    p = path
    while not p.exists() and p != p.parent:
        p = p.parent
    return shutil.disk_usage(p).free / 1e9


def slurm_left_s() -> float | None:
    job = os.environ.get("SLURM_JOB_ID")
    if not job:
        return None
    left = sh(f"squeue -h -j {job} -o %L")
    if not left or left.upper() in ("UNLIMITED", "NOT_SET", "INVALID"):
        return None
    days, _, hms = left.rpartition("-")
    parts = [int(x) for x in hms.split(":") if x.isdigit()]
    while len(parts) < 3:
        parts.insert(0, 0)
    return (int(days) if days.isdigit() else 0) * 86400 + parts[0] * 3600 + parts[1] * 60 + parts[2]


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def preflight(spec: dict, gi: dict, pilot: bool, allow_dirty: bool = False) -> dict:
    """Everything that can be checked before a single repetition runs. errors refuse the run."""
    g, errors, warnings, inputs = spec["guard"], [], [], {}
    if not spec["benches"]:
        errors.append("no [[bench]] in the spec")
    for b in spec["benches"]:
        if "name" not in b or "run" not in b:
            errors.append(f"a bench lacks name or run: {b}")
            continue
        known = set(b.get("params", {}))
        for key in ("setup", "run"):
            missing = placeholders(b.get(key, "")) - known
            if missing:
                errors.append(f"bench {b['name']}: {key} uses {sorted(missing)} but params has no such key")
        for k, rx in list(b.get("metrics", {}).items()) + ([("check", b["check"])] if b.get("check") else []):
            try:
                re.compile(rx)
            except re.error as exc:
                errors.append(f"bench {b['name']}: regex of {k} does not compile ({exc})")
    for rel in g.get("inputs", []):
        full = os.path.expanduser(os.path.expandvars(str(rel)))
        p = Path(full) if os.path.isabs(full) else ROOT / full
        if not p.exists():
            errors.append(f"input {rel} does not exist")
            continue
        inputs[rel] = sha256_file(p) if p.is_file() else "directory"
        want = g.get("inputs_sha256", {}).get(rel)
        if want and want != inputs[rel]:
            errors.append(f"input {rel} is not the expected version (sha256 {inputs[rel][:12]}, expected {want[:12]})")
    disk = {}
    for label, path in (("results", results_root()), ("LAB_DATA", Path(os.environ["LAB_DATA"]) if os.environ.get("LAB_DATA") else None)):
        if path is None:
            continue
        disk[label] = round(free_gb(path), 2)
        if disk[label] < float(g["min_free_gb"]):
            errors.append(f"only {disk[label]:.1f} GB free for {label} (needs {g['min_free_gb']} GB)")
    left = slurm_left_s()
    hours = float(g["max_hours"] or 0)
    if not pilot:
        if gi["dirty"] and not allow_dirty:
            errors.append("code differs from the last commit (files: " + ", ".join(gi["dirty_files"][:5]) + "): "
                          "commit and push first so every number traces to a commit")
        if hours > float(g["approve_over_hours"]) and not str(g.get("approved", "")).strip():
            errors.append(f"budget {hours:g} h is over {g['approve_over_hours']:g} h: the author must approve "
                          "(set approved = \"<who> <date>\" in [guard] and push)")
        if left is not None and hours and left < hours * 3600:
            errors.append(f"the Slurm job has {left / 3600:.1f} h left but the budget is {hours:g} h: raise --time")
    elif left is not None and left < 600:
        warnings.append(f"the Slurm job has only {left / 60:.0f} min left")
    return {"ok": not errors, "errors": errors, "warnings": warnings, "inputs": inputs, "free_gb": disk,
            "slurm_left_s": left, "checked": now_iso()}


def validate(r: dict, b: dict, out_text: str, row: dict) -> tuple[str, str]:
    """Final status of a repetition and why it is not usable ('' when it is)."""
    if r["status"] != "ok":
        return r["status"], f"exit status {r['status']}"
    if b.get("check") and not re.search(b["check"], out_text, flags=re.M):
        return "invalid", f"output does not match check {b['check']!r}"
    missing = [k for k in b.get("metrics", {}) if row.get(f"metric_{k}") in ("", None)]
    if missing and b.get("require_metrics", True):
        return "invalid", f"metric {', '.join(missing)} not found in the output"
    return "ok", ""


class Progress:
    """<stamp>.progress.json, rewritten after every repetition so a stalled or failing run is visible at once."""

    def __init__(self, path: Path, base: dict):
        self.path, self.state = path, dict(base, status="running", updated=now_iso())
        self.write()

    def write(self, **kw) -> None:
        self.state.update(kw, updated=now_iso())
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.state, indent=1, default=str), encoding="utf-8")
        tmp.replace(self.path)


def pilot_file(out_dir: Path, spec: dict, commit: str) -> Path:
    return out_dir / "pilot" / f"{spec['sha'][:12]}-{(commit or 'nocommit')[:12]}.json"


# ------------------------------------------------------------------------------------------------ commands
def cmd_preflight(a: argparse.Namespace) -> int:
    spec = load_spec(Path(a.spec))
    pre = preflight(spec, git_info(), a.pilot)
    for e in pre["errors"]:
        print("REFUSED:", e)
    for w in pre["warnings"]:
        print("warning:", w)
    print("preflight ok" if pre["ok"] else "preflight failed")
    return 0 if pre["ok"] else 3


def cmd_run(a: argparse.Namespace) -> int:
    signal.signal(signal.SIGTERM, _on_signal)
    signal.signal(signal.SIGINT, _on_signal)
    spec_path = Path(a.spec)
    spec = load_spec(spec_path)
    g, exp = spec["guard"], spec["exp"]
    machine = a.machine or os.environ.get("LAB_MACHINE") or socket.gethostname().split(".")[0]
    benches = [b for b in spec["benches"] if not a.only or a.only in b.get("name", "")]
    spec["benches"] = benches
    if a.dry:
        for b in benches:
            print(f"== {b.get('name')}\n   setup: {b.get('setup', '-')}\n   run: {b.get('run')}")
        return 0
    gi = git_info()
    out_dir = results_root() / machine / exp
    (out_dir / "logs").mkdir(parents=True, exist_ok=True)
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S") + ("-pilot" if a.pilot else "")
    base = {"stamp": stamp, "spec": str(spec_path), "spec_sha": spec["sha"], "exp": exp, "machine": machine,
            "mode": "pilot" if a.pilot else "full", "commit": gi["commit"], "started": now_iso(),
            "slurm_job": os.environ.get("SLURM_JOB_ID"), "lab_run_id": os.environ.get("LAB_RUN_ID"),
            "budget_h": float(g["max_hours"] or 0), "benches": [b.get("name") for b in benches]}
    prog = Progress(out_dir / f"{stamp}.progress.json", base)
    pre = preflight(spec, gi, a.pilot, a.allow_dirty)
    pilot_rec = None
    if pre["ok"] and not a.pilot and g["pilot"] and not a.skip_pilot:
        pf = pilot_file(out_dir, spec, gi["commit"])
        pilot_rec = json.loads(pf.read_text(encoding="utf-8")) if pf.exists() else None
        if not pilot_rec or pilot_rec.get("verdict") != "ok":
            pre["ok"] = False
            pre["errors"].append("no passing pilot for this spec, commit and machine: run "
                                 f"`python3 harness/bench.py run {spec_path} --pilot` first"
                                 + (f" (last pilot: {pilot_rec.get('verdict')}: {'; '.join(pilot_rec.get('reasons', []))})"
                                    if pilot_rec else ""))
    for w in pre["warnings"]:
        print("warning:", w)
    if not pre["ok"]:
        for e in pre["errors"]:
            print("REFUSED:", e, file=sys.stderr)
        prog.write(status="refused", reason="; ".join(pre["errors"]), preflight=pre)
        return 3
    if a.skip_pilot and not a.pilot:
        print(f"pilot skipped: {a.skip_pilot}")
    prog.write(preflight=pre, pilot_skipped=a.skip_pilot or "")
    return run_pilot(a, spec, gi, machine, out_dir, stamp, prog, pre) if a.pilot else \
        run_full(a, spec, gi, machine, out_dir, stamp, prog, pre, pilot_rec)


def _row_base(run_id, exp, machine, name, rep, r, params, notes):
    return {"run_id": run_id, "exp": exp, "machine": machine, "bench": name, "rep": rep, **r,
            **{f"param_{k}": v for k, v in params.items()}, "notes": notes}


def _metrics(row: dict, b: dict, out_path: Path) -> str:
    text = out_path.read_text(encoding="utf-8", errors="ignore") if out_path.exists() else ""
    for k, rx in b.get("metrics", {}).items():
        found = re.findall(rx, text, flags=re.M)
        row[f"metric_{k}"] = found[-1] if found else ""
    return text


def run_pilot(a, spec, gi, machine, out_dir, stamp, prog, pre) -> int:
    """Setup + one repetition of every bench: the cheapest proof that the full run can work, and its timing."""
    g, exp = spec["guard"], spec["exp"]
    pdir = out_dir / "pilot"
    (pdir / "logs").mkdir(parents=True, exist_ok=True)
    rows, report, reasons = [], [], []
    for i, b in enumerate(spec["benches"]):
        if STOP["reason"]:
            break
        name, params = b["name"], b.get("params", {})
        fmt = lambda s: str(s).format(**params)  # noqa: E731
        timeout = float(b.get("timeout_s", 1800))
        env = dict(os.environ, **{k: str(v) for k, v in b.get("env", {}).items()}, LAB_MACHINE=machine, LAB_EXP=exp,
                   LAB_BENCH=name, LAB_PILOT="1")
        run_id = f"{stamp}_{name}"
        item = {"bench": name, "setup_s": 0.0, "rep_s": None, "status": "ok", "reason": ""}
        prog.write(bench=name, bench_index=i + 1, phase="setup")
        if b.get("setup"):
            r = run_once(fmt(b["setup"]), env, b.get("cores"), timeout, pdir / "logs" / f"{run_id}_setup")
            item["setup_s"] = r["wall_s"]
            rows.append(_row_base(run_id, exp, machine, name, "setup", r, params, "pilot setup"))
            if r["status"] != "ok":
                item.update(status=r["status"], reason=f"setup {r['status']} (logs/{run_id}_setup.err)")
        if item["status"] == "ok":
            prog.write(phase="repetition")
            lp = pdir / "logs" / f"{run_id}_r0"
            r = run_once(fmt(b["run"]), env, b.get("cores"), timeout, lp)
            row = _row_base(run_id, exp, machine, name, 0, r, params, "pilot")
            text = _metrics(row, b, Path(f"{lp}.out"))
            st, why = validate(r, b, text, row)
            row["status"] = st
            rows.append(row)
            item.update(rep_s=r["wall_s"], status=st, reason=why and f"{why} (logs/{run_id}_r0.out)")
        if item["status"] != "ok":
            reasons.append(f"{name}: {item['reason']}")
        report.append(item)
        print(f"   pilot {name}: {item['status']}" + (f" ({item['reason']})" if item["reason"] else
                                                     f", setup {item['setup_s']:.1f} s, one repetition {item['rep_s']:.1f} s"))
    if STOP["reason"]:
        reasons.append(STOP["reason"])
    by_name = {it["bench"]: it for it in report}
    proj = 0.0
    for b in spec["benches"]:
        it = by_name.get(b["name"])
        if it and it["rep_s"] is not None:
            proj += it["setup_s"] + (int(b.get("reps", 5)) + int(b.get("warmup", 1))) * it["rep_s"]
    proj_h = proj / 3600
    hours, appr = float(g["max_hours"] or 0), float(g["approve_over_hours"])
    verdict = "ok" if not reasons else "failed"
    if verdict == "ok" and hours and proj_h > hours:
        verdict = "over_budget"
        reasons.append(f"projected {proj_h:.2f} h exceeds the budget max_hours = {hours:g}")
    if verdict == "ok" and proj_h > appr and not str(g.get("approved", "")).strip():
        verdict = "needs_approval"
        reasons.append(f"projected {proj_h:.2f} h is over {appr:g} h: set max_hours and approved = \"<who> <date>\" "
                       "in [guard]")
    if verdict == "ok" and not hours:
        print(f"   note: no time budget set; projected {proj_h:.2f} h (set max_hours to let the run stop itself "
              "when it falls behind)")
    with open(pdir / f"{stamp}.csv", "w", newline="", encoding="utf-8") as f:
        cols = sorted({k for r in rows for k in r}, key=lambda k: (k not in FIXED, k))
        w = csv.DictWriter(f, fieldnames=cols)
        w.writeheader()
        w.writerows(rows)
    rec = {"verdict": verdict, "reasons": reasons, "projected_h": round(proj_h, 4), "benches": report,
           "spec": str(a.spec), "spec_sha": spec["sha"], "commit": gi["commit"], "dirty": gi["dirty"],
           "machine": machine, "stamp": stamp, "finished": now_iso(), "preflight": pre}
    pilot_file(out_dir, spec, gi["commit"]).write_text(json.dumps(rec, indent=1, default=str), encoding="utf-8")
    prog.write(status="finished" if verdict == "ok" else "aborted" if STOP["reason"] else "finished",
               verdict=verdict, reason="; ".join(reasons), projected_h=round(proj_h, 4), phase="done")
    print(f"== pilot verdict: {verdict}" + (f" ({'; '.join(reasons)})" if reasons else f", full run about {dur(proj)}"))
    return 0 if verdict == "ok" else (5 if STOP["reason"] else 6)


def run_full(a, spec, gi, machine, out_dir, stamp, prog, pre, pilot_rec) -> int:
    g, exp = spec["guard"], spec["exp"]
    hours = float(g["max_hours"] or 0)
    est = {it["bench"]: it for it in (pilot_rec or {}).get("benches", [])}
    t_start = time.time()
    total = sum(int(b.get("reps", 5)) + int(b.get("warmup", 1)) for b in spec["benches"])
    done = bad = measured = measured_bad = 0
    abort, stopped, verdict_reasons = None, [], []
    bench_status = {b["name"]: "not run" for b in spec["benches"]}
    for bi, b in enumerate(spec["benches"]):
        if abort:
            break
        name, params = b["name"], b.get("params", {})
        run_id = f"{stamp}_{name}"
        fmt = lambda s: str(s).format(**params)  # noqa: E731
        reps, warm = int(b.get("reps", 5)), int(b.get("warmup", 1))
        timeout = float(b.get("timeout_s", 1800))
        env = dict(os.environ, **{k: str(v) for k, v in b.get("env", {}).items()}, LAB_MACHINE=machine, LAB_EXP=exp,
                   LAB_BENCH=name)
        print(f"== {run_id}: {reps} reps + {warm} warm-up on {machine}")
        csv_path = out_dir / f"{run_id}.csv"
        metrics = b.get("metrics", {})
        cols = FIXED + [f"param_{k}" for k in params] + [f"metric_{k}" for k in metrics] + ["notes"]
        record = {"spec": str(a.spec), "spec_sha256": spec["sha"], "exp": exp, "description": spec["meta"].get("description", ""),
                  "started": now_iso(), "machine_label": machine, "machine": machine_info(machine), "git": gi,
                  "bench": b, "guard": g, "preflight": pre, "pilot": (pilot_rec or {}).get("stamp"),
                  "pilot_skipped": a.skip_pilot or ""}
        bench_stop = None
        times = []
        b_measured = b_bad = 0
        with open(csv_path, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
            w.writeheader()
            prog.write(bench=name, bench_index=bi + 1, phase="setup")
            if b.get("setup"):
                r = run_once(fmt(b["setup"]), env, b.get("cores"), timeout, out_dir / "logs" / f"{run_id}_setup")
                record["setup"] = r
                if r["status"] != "ok":
                    w.writerow(_row_base(run_id, exp, machine, name, "setup", r, params, "setup failed"))
                    bench_stop = f"setup {r['status']} (logs/{run_id}_setup.err)"
            consec = 0
            for i in ([] if bench_stop else range(-warm, reps)):
                if STOP["reason"]:
                    abort = STOP["reason"]
                    break
                lp = out_dir / "logs" / f"{run_id}_r{i}"
                r = run_once(fmt(b["run"]), env, b.get("cores"), timeout, lp)
                row = _row_base(run_id, exp, machine, name, i, r, params, "warmup" if i < 0 else "")
                text = _metrics(row, b, Path(f"{lp}.out"))
                st, why = validate(r, b, text, row)
                if st == "aborted":
                    abort = STOP["reason"] or "aborted"
                row["status"] = st
                if why:
                    row["notes"] = (row["notes"] + "; " if row["notes"] else "") + why
                w.writerow(row)
                f.flush()
                times.append(r["wall_s"])
                done += 1
                is_bad = st != "ok"
                bad += is_bad
                if i >= 0:
                    measured += 1
                    measured_bad += is_bad
                    b_measured += 1
                    b_bad += is_bad
                consec = consec + 1 if is_bad else 0
                print(f"   rep {i:>3}: {st:7} {r['wall_s']:.3f} s" + (f"  ({why})" if why else ""))
                # ---- guards
                if abort:
                    break
                if consec >= int(g["fail_fast"]):
                    bench_stop = f"{consec} consecutive repetitions not usable (last: {why})"
                    break
                if done >= 4 and bad / done > float(g["max_fail_ratio"]):
                    abort = f"{bad} of {done} repetitions not usable (limit {g['max_fail_ratio']:.0%}), last: {why}"
                    break
                elapsed = time.time() - t_start
                left_here = (reps - 1 - i) * statistics.mean(times)
                left_later = 0.0
                for nb in spec["benches"][bi + 1:]:
                    it = est.get(nb["name"])
                    per = it["rep_s"] if it and it.get("rep_s") is not None else statistics.mean(times)
                    left_later += (it["setup_s"] if it else 0.0) + (int(nb.get("reps", 5)) + int(nb.get("warmup", 1))) * per
                eta = left_here + left_later
                if hours and elapsed + eta > hours * 3600 * 1.10:
                    abort = f"budget: {dur(elapsed)} used and about {dur(eta)} left, over the {hours:g} h budget"
                    break
                for label, path in (("results", results_root()),
                                    ("LAB_DATA", Path(os.environ["LAB_DATA"]) if os.environ.get("LAB_DATA") else None)):
                    if path is not None and free_gb(path) < float(g["min_free_gb"]):
                        abort = f"disk: only {free_gb(path):.1f} GB free for {label}"
                prog.write(phase="repetition", rep_done=done, rep_total=total, bad=bad,
                           bad_ratio=round(bad / done, 3), elapsed_s=round(elapsed), eta_s=round(eta),
                           last_rep_s=r["wall_s"], last_status=st, last_reason=why)
                if abort:
                    break
        if bench_stop:
            bench_status[name] = f"stopped: {bench_stop}"
        elif b_measured < reps:
            bench_status[name] = "incomplete: " + (abort or "run ended early")
        elif b_bad / max(b_measured, 1) > float(g["max_fail_ratio"]):
            bench_status[name] = f"{b_bad} of {b_measured} measured repetitions not usable"
        else:
            bench_status[name] = "ok"
        if bench_stop:
            stopped.append(f"{name}: {bench_stop}")
            print(f"   bench stopped: {bench_stop}")
            if len(stopped) >= 2 and not abort:
                abort = "two benches stopped: the cause is probably shared, so the remaining benches are not run"
        record.update(finished=now_iso(), stopped=bench_stop or "", aborted=abort or "")
        (out_dir / f"{run_id}.meta.json").write_text(json.dumps(record, indent=1, default=str), encoding="utf-8")
    if abort:
        verdict_reasons.append(abort)
    verdict_reasons += stopped
    if measured and measured_bad / measured > float(g["max_fail_ratio"]):
        verdict_reasons.append(f"{measured_bad} of {measured} measured repetitions not usable")
    verdict = "ok" if not verdict_reasons else "invalid"
    vrec = {"verdict": verdict, "reasons": verdict_reasons, "stamp": stamp, "spec": str(a.spec), "spec_sha": spec["sha"],
            "commit": gi["commit"], "machine": machine, "repetitions": done, "not_usable": bad,
            "measured": measured, "measured_not_usable": measured_bad, "finished": now_iso(),
            "elapsed_h": round((time.time() - t_start) / 3600, 4), "benches": bench_status,
            "pilot": (pilot_rec or {}).get("stamp"),
            "pilot_skipped": a.skip_pilot or ""}
    (out_dir / f"{stamp}.verdict.json").write_text(json.dumps(vrec, indent=1), encoding="utf-8")
    prog.write(status="aborted" if abort else "finished", verdict=verdict, reason="; ".join(verdict_reasons),
               phase="done", rep_done=done, bad=bad, elapsed_s=round(time.time() - t_start), eta_s=0)
    print(f"== verdict: {verdict}" + (f" ({'; '.join(verdict_reasons)})" if verdict_reasons else ""))
    return 5 if abort else (0 if verdict == "ok" else 1)


def cmd_summary(a: argparse.Namespace) -> int:
    rows = list(csv.DictReader(open(a.csv, encoding="utf-8")))
    groups: dict = {}
    for r in rows:
        if r.get("status") != "ok" or r.get("notes") == "warmup" or r.get("rep") == "setup":
            continue
        groups.setdefault(r["bench"], []).append(r)
    for bench, rs in groups.items():
        print(f"{bench}  (n={len(rs)})")
        for col in rs[0]:
            vals = [num(r[col]) for r in rs if r.get(col) not in ("", None)]
            vals = [v for v in vals if isinstance(v, float)]
            if col in ("rep",) or not vals:
                continue
            q = statistics.quantiles(vals, n=4) if len(vals) >= 2 else [vals[0]] * 3
            print(f"   {col:24} median {statistics.median(vals):.6g}  IQR {q[0]:.6g}..{q[2]:.6g}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("spec")
    r.add_argument("--machine")
    r.add_argument("--only")
    r.add_argument("--dry", action="store_true")
    r.add_argument("--pilot", action="store_true", help="setup + one repetition per bench, then a verdict")
    r.add_argument("--skip-pilot", metavar="REASON", default="",
                   help="full run without a passing pilot; the reason is recorded with the results")
    r.add_argument("--allow-dirty", action="store_true", help="kept for old jobs; a full run still refuses dirty code")
    r.set_defaults(func=cmd_run)
    p = sub.add_parser("preflight")
    p.add_argument("spec")
    p.add_argument("--pilot", action="store_true")
    p.set_defaults(func=cmd_preflight)
    s = sub.add_parser("summary")
    s.add_argument("csv")
    s.set_defaults(func=cmd_summary)
    a = ap.parse_args()
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
