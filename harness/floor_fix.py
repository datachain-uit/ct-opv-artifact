#!/usr/bin/env python3
"""Re-price every stored result under the calldata-floor rules as the EIPs state them.

The collectors of this repository priced a calldata floor as a surcharge,

    gas = floor_price_per_byte * bytes + execution,

and left the 21000 base of a transaction out.  The EIPs make the floor an alternative, not a
surcharge.  Read at eips.ethereum.org on 2026-12-20:

  before EIP-7623 ("cancun" in this repository)
      tx.gasUsed = 21000 + 4*tokens + execution_gas
  EIP-7623, Final ("prague" here)
      tx.gasUsed = 21000 + max(4*tokens + execution_gas, 10*tokens)
  EIP-7976, Last Call ("glamsterdam", the "scheduled floor" here)
      tx.gasUsed = 21000 + max(4*tokens + execution_gas, 16*floor_tokens)

  tokens       = zero_bytes + 4*nonzero_bytes      (4 gas a zero byte, 16 a non-zero byte)
  floor_tokens = 4*(zero_bytes + nonzero_bytes)    (64 gas a byte, zero or not)

  EIP-7825: the gas limit of a transaction may not exceed 2**24 = 16,777,216.  The limit has to
  cover the whole of tx.gasUsed, so the figure compared with the cap includes the 21000.

This script edits nothing and overwrites nothing that it did not write itself.  It reads the
published tables, splits each old Cancun figure into the calldata it charged and the execution
that remains, applies the three rules, writes a new table beside each old one with the suffix
_V2, recomputes what the old reports derived, and writes results/FLOOR_FIX_REPORT.md.

What is measured and what is modelled stays exactly as the old files had it:
  - bytes, zero bytes, verifier hashes and folded elements are counters of the reference
    implementations (measured);
  - the execution gas of a hash-based verification is the four-term law of E4 applied to those
    counters (modelled); for WHIR the law is applied outside what it was calibrated on (estimate);
  - the execution gas of the pairing route (E5) and of the 20 shapes of E4 is read from the EVM
    (measured).

Usage: python3 harness/floor_fix.py        (from anywhere; paths are relative to the repository)
"""
import collections
import csv
import hashlib
import json
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASE = 21000                                   # intrinsic gas of any transaction
CAP = 2 ** 24                                  # EIP-7825
P_HASH, P_FOLD, P_WORD = 312.94, 382.57, 163.54   # the four-term law of E4, as the collectors carry it
RULES = ("cancun", "prague", "7976")
RULE_NAME = {"cancun": "Cancun (no floor)", "prague": "Prague (EIP-7623)", "7976": "EIP-7976"}

IN = {
    "model": "results/workstation/MODEL.csv",
    "e1": "results/workstation/E1/E1_all.csv",
    "e2": "results/workstation/E2/E2_all.csv",
    "shapes": "results/workstation/SHAPES.json",
    "e4": "results/workstation/E4/20261218-e4-shapes.csv",
    "e5_pairing": "results/workstation/E5/20261218-e5-pairing.csv",
    "e5_breakeven": "results/workstation/E5/20261218-e5-breakeven.csv",
    "e9": "results/ad-Precision-7920-Tower/E9_CURVE.csv",
    "e11": "results/ad-Precision-7920-Tower/E11_SURFACE.csv",
}
OUT = {
    "model": "results/workstation/MODEL_V2.csv",
    "e4": "results/workstation/E4/20261218-e4-shapes_V2.csv",
    "e5_pairing": "results/workstation/E5/20261218-e5-pairing_V2.csv",
    "e5_breakeven": "results/workstation/E5/20261218-e5-breakeven_V2.csv",
    "e9": "results/ad-Precision-7920-Tower/E9_CURVE_V2.csv",
    "e11": "results/ad-Precision-7920-Tower/E11_SURFACE_V2.csv",
    "report": "results/FLOOR_FIX_REPORT.md",
}

SRC_COUNTERS = "measured: counters of the reference implementation"
SRC_EXEC_LAW = "modelled: four-term law of E4 on the measured counters"
SRC_EXEC_WHIR = "estimate: four-term law of E4 outside its calibration (WHIR adds sumcheck rounds)"
SRC_EXEC_EVM = "measured: executionGasUsed on the pinned EVM"

NEW_COLS = ["nonzero", "calldata_std", "exec", "exec_over_calldata_std", "floor_7623", "floor_7976",
            "tx_cancun", "tx_prague", "tx_7976", "floor_binds_prague", "floor_binds_7976",
            "over_cap_cancun", "over_cap_prague", "over_cap_7976", "slack_7623", "slack_7976"]


def die(msg):
    sys.exit("floor_fix: " + msg)


def need(cond, msg):
    if not cond:
        die("check failed: " + msg)


def n(x):
    """A gas figure with thousands separators; a median between two integers keeps its half."""
    if isinstance(x, str):
        x = float(x)
    return "{:,}".format(int(x)) if x == int(x) else "{:,.1f}".format(x)


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()[:12]


def read_csv(rel):
    with open(ROOT / rel, newline="") as f:
        return list(csv.DictReader(f))


def price(nonzero, zero, ex):
    """The three rules for one transaction.  Everything is an integer number of gas."""
    nonzero, zero, ex = int(nonzero), int(zero), int(ex)
    b = nonzero + zero
    std = 16 * nonzero + 4 * zero               # 4 * tokens
    f7623 = 40 * nonzero + 10 * zero            # 10 * tokens
    f7976 = 64 * b                              # 16 * floor_tokens
    run = std + ex                              # what the transaction costs when no floor binds
    d = {
        "nonzero": nonzero, "calldata_std": std, "exec": ex,
        "exec_over_calldata_std": "%.4f" % (ex / std),
        "floor_7623": f7623, "floor_7976": f7976,
        "tx_cancun": BASE + run,
        "tx_prague": BASE + max(run, f7623),
        "tx_7976": BASE + max(run, f7976),
        "floor_binds_prague": int(f7623 > run),
        "floor_binds_7976": int(f7976 > run),
        "slack_7623": f7623 - run,
        "slack_7976": f7976 - run,
    }
    for r in RULES:
        d["over_cap_" + r] = int(d["tx_" + r] > CAP)
    return d


def law(vhash, folded, nbytes):
    return vhash * P_HASH + folded * P_FOLD + (nbytes / 32.0) * P_WORD


def write_csv(key, cols, rows):
    rel = OUT[key]
    need(rel.endswith("_V2.csv"), "refusing to write %s" % rel)
    with open(ROOT / rel, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="raise", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


# ---------------------------------------------------------------------------------------------
# MODEL: the workload vectors of E1 and E2, the shapes, and the old table
# ---------------------------------------------------------------------------------------------
def median_by_bench(rel):
    """The medians model.py takes: over the repetitions of each bench, warm-up and failures left out."""
    acc = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in read_csv(rel):
        if r.get("notes") == "warmup" or r.get("status") not in (None, "", "ok"):
            continue
        for k, v in r.items():
            if k.startswith("metric_"):
                try:
                    acc[r["bench"]][k[7:]].append(float(v))
                except (TypeError, ValueError):
                    pass
    return {b: {k: statistics.median(v) for k, v in d.items()} for b, d in acc.items()}


def load_model():
    work = median_by_bench(IN["e1"])
    for bench, m in median_by_bench(IN["e2"]).items():
        work.setdefault(bench, {}).update(m)
    shapes = json.load(open(ROOT / IN["shapes"]))
    old = {(r["config"], r["fork"]): r for r in read_csv(IN["model"])}
    need(len(old) == 27, "MODEL.csv should hold 9 configurations by 3 forks")
    old_price = {"cancun": (16, 4), "prague": (40, 10), "glamsterdam": (64, 64)}
    out = []
    for cfg in sorted(work):
        m = work[cfg]
        for p in ("stir", "fri", "whir"):
            b, z, vh = m[p + "_bytes"], m[p + "_bytes_zero"], m[p + "_vhash"]
            need(b == int(b) and z == int(z) and vh == int(vh), "non-integer counter in %s %s" % (cfg, p))
            b, z, vh = int(b), int(z), int(vh)
            folded = shapes[cfg][p]["folded_elements"]
            ex_law = law(vh, folded, b)
            o = {}
            for fork, (a, c) in old_price.items():
                # model.py, line for line: the stored figure must come back before it is taken apart
                g = "%.0f" % ((b - z) * a + z * c + ex_law)
                need(g == old[(cfg, fork)][p + "_gas"],
                     "MODEL.csv %s %s %s: stored %s, recomputed %s" % (cfg, fork, p, old[(cfg, fork)][p + "_gas"], g))
                o[fork] = int(g)
            ex = o["cancun"] - (16 * (b - z) + 4 * z)
            need(abs(ex - ex_law) <= 0.5 + 1e-6, "execution split of %s %s is off the law" % (cfg, p))
            row = {"config": cfg, "deg": int(cfg[1:3]), "rate": int(cfg[-1]), "proto": p,
                   "bytes": b, "zero": z, "vhash": vh, "folded": folded,
                   "vtime_ms": "%.2f" % m[p + "_vtime_ms"],
                   "old_gas_cancun": o["cancun"], "old_gas_prague": o["prague"],
                   "old_gas_glamsterdam": o["glamsterdam"],
                   "old_over_tx_cap": " ".join(f for f in old_price if p in old[(cfg, f)]["over_tx_cap"].split())}
            row.update(price(b - z, z, ex))
            row["counters_source"] = SRC_COUNTERS + (" (E2)" if p == "whir" else " (E1)") + "; folded from SHAPES.json"
            row["exec_source"] = SRC_EXEC_WHIR if p == "whir" else SRC_EXEC_LAW
            out.append(row)
    for cfg in sorted(work):
        here = [r for r in out if r["config"] == cfg]
        for rule in RULES:
            win = min(here, key=lambda r: r["tx_" + rule])["proto"]
            for r in here:
                r["gas_winner_" + rule] = win
    return out


MODEL_COLS = (["config", "deg", "rate", "proto", "bytes", "zero", "vhash", "folded", "vtime_ms",
               "old_gas_cancun", "old_gas_prague", "old_gas_glamsterdam", "old_over_tx_cap"] + NEW_COLS +
              ["gas_winner_cancun", "gas_winner_prague", "gas_winner_7976", "counters_source", "exec_source"])


# ---------------------------------------------------------------------------------------------
# E9 and E11: one row a point, the counters and the old prices side by side
# ---------------------------------------------------------------------------------------------
def load_points(key):
    rows = read_csv(IN[key])
    out = []
    quirk = 0
    for r in rows:
        b, z = int(r["bytes"]), int(r["zero"])
        vh, folded = int(r["vhash"]), int(r["folded"])
        need(int(r["words_ceil"]) == -(-b // 32), "words_ceil of %s" % r["bench"])
        std = 16 * (b - z) + 4 * z
        old_c, old_p, old_g = int(r["gas_cancun"]), int(r["gas_prague"]), int(r["gas_glamsterdam"])
        ex = old_c - std
        ex_law = law(vh, folded, b)
        need(abs(ex - ex_law) <= 0.5 + 1e-6, "%s %s: execution split is off the law" % (r["bench"], r["proto"]))
        need("%.0f" % (64 * b + ex_law) == r["gas_glamsterdam"], "%s %s: gas_glamsterdam is not 64*bytes + execution" % (r["bench"], r["proto"]))
        need(int(r["over_cap"]) == int(old_g > CAP), "%s: stored over_cap" % r["bench"])
        quirk += old_p == old_c
        row = dict(r)
        for k in ("gas_cancun", "gas_prague", "gas_glamsterdam", "over_cap"):
            row["old_" + k] = row.pop(k)
        row.update(price(b - z, z, ex))
        row["counters_source"] = SRC_COUNTERS
        row["exec_source"] = SRC_EXEC_LAW
        # typed copies for the analysis below; they are not written
        row["_"] = {"deg": int(r["deg"]), "rate": int(r["rate"]), "g": int(r["g"]), "folding": int(r["folding"]),
                    "bytes": b, "zero": z, "vhash": vh, "prover_s": float(r["prover_s"]),
                    "old_cancun": old_c, "old_prague": old_p, "old_glam": old_g,
                    "fk": int(r["fk"]) if "fk" in r else None}
        out.append(row)
    cols = [("old_" + c if c in ("gas_cancun", "gas_prague", "gas_glamsterdam", "over_cap") else c)
            for c in rows[0].keys()] + NEW_COLS + ["counters_source", "exec_source"]
    return out, cols, quirk


# ---------------------------------------------------------------------------------------------
# E4: the 20 shapes whose execution gas was read from the EVM (the only measured hash-route exec)
# ---------------------------------------------------------------------------------------------
E4_FIELDS = ["shape", "hash_calls", "bytes", "zero_bytes", "calldata_gas", "exec_full", "exec_hash_part",
             "exec_fold_part", "exec_read_part", "leaves", "words", "gas_measured", "gas_predicted_2term",
             "error_2term_pct", "gas_per_hash_implied"]


def load_e4():
    """The file on disk has 13 names in its header and 15 fields a row: the header predates the two
    columns fri_model_check.mjs now prints (leaves, words).  Rows are read by position and the two
    identities that pin the positions are checked."""
    out = []
    with open(ROOT / IN["e4"], newline="") as f:
        for i, rec in enumerate(csv.reader(f)):
            if i == 0 or len(rec) != len(E4_FIELDS):
                continue
            r = dict(zip(E4_FIELDS, rec))
            b, z, ex = int(r["bytes"]), int(r["zero_bytes"]), int(r["exec_full"])
            need(16 * (b - z) + 4 * z == int(r["calldata_gas"]), "E4 %s: calldata_gas" % r["shape"])
            need(int(r["calldata_gas"]) + ex == int(r["gas_measured"]), "E4 %s: gas_measured" % r["shape"])
            need(int(r["words"]) == -(-b // 32), "E4 %s: words" % r["shape"])
            ex_law = law(int(r["hash_calls"]), int(r["leaves"]), b)
            row = {"shape": r["shape"], "hash_calls": int(r["hash_calls"]), "leaves": int(r["leaves"]),
                   "bytes": b, "zero": z, "old_gas_measured_cancun": int(r["gas_measured"]),
                   "exec_law": "%.0f" % ex_law, "exec_law_error_pct": "%.2f" % (100 * (ex_law - ex) / ex)}
            row.update(price(b - z, z, ex))
            row["counters_source"] = "measured: calldata of the call, byte by byte"
            row["exec_source"] = SRC_EXEC_EVM
            out.append(row)
    need(len(out) == 20, "E4 should hold 20 shapes, found %d" % len(out))
    return out


E4_COLS = (["shape", "hash_calls", "leaves", "bytes", "zero", "old_gas_measured_cancun"] + NEW_COLS +
           ["exec_law", "exec_law_error_pct", "counters_source", "exec_source"])


# ---------------------------------------------------------------------------------------------
# E5: the pairing route, and where it crosses the hash route
# ---------------------------------------------------------------------------------------------
def load_pairing():
    out = []
    for r in read_csv(IN["e5_pairing"]):
        if not r["public_inputs"].isdigit():
            continue                      # the trailer line the script prints after the table
        b, ex = int(r["calldata_bytes"]), int(r["exec_gas"])
        intr_c = int(r["pairing_total_cancun"]) - ex          # 16*nonzero + 4*zero
        intr_p = int(r["pairing_total_prague"]) - ex          # 40*nonzero + 10*zero, added by the old script
        need((intr_c - 4 * b) % 12 == 0, "E5 n=%s: zero bytes do not come out whole" % r["public_inputs"])
        nz = (intr_c - 4 * b) // 12
        z = b - nz
        need(40 * nz + 10 * z == intr_p, "E5 n=%s: the two old totals disagree about the zero bytes" % r["public_inputs"])
        row = {"public_inputs": int(r["public_inputs"]), "calldata_bytes": b, "zero": z,
               "old_pairing_total_cancun": int(r["pairing_total_cancun"]),
               "old_pairing_total_prague": int(r["pairing_total_prague"])}
        row.update(price(nz, z, ex))
        row["counters_source"] = "measured: calldata of the call, byte by byte (zero bytes recovered from the two old totals)"
        row["exec_source"] = SRC_EXEC_EVM + " (hard fork Cancun)"
        out.append(row)
    need(len(out) == 12, "E5 pairing table should hold 12 rows")
    return out


PAIRING_COLS = (["public_inputs", "calldata_bytes", "zero", "old_pairing_total_cancun", "old_pairing_total_prague"] +
                NEW_COLS + ["counters_source", "exec_source"])


def crossing(xs, ys, target):
    """Where the piecewise-linear curve through (xs, ys) reaches target, or which side it misses on."""
    if target < ys[0]:
        return None, "below"
    if target > ys[-1]:
        return None, "above"
    for i in range(len(xs) - 1):
        if ys[i] <= target <= ys[i + 1]:
            return xs[i] + (target - ys[i]) / (ys[i + 1] - ys[i]) * (xs[i + 1] - xs[i]), "inside"
    die("pairing curve is not monotone")


def breakeven(model, pairing):
    old = {(r["config"], r["fork"]): r for r in read_csv(IN["e5_breakeven"])}
    xs = [r["public_inputs"] for r in pairing]
    # the old table must come back from the old figures before the method is reused
    for (cfg, fork), r in old.items():
        ys = [p["old_pairing_total_" + fork] for p in pairing]
        x, side = crossing(xs, ys, int(r["hash_route_gas"]))
        stir = [m for m in model if m["config"] == cfg and m["proto"] == "stir"][0]
        need(int(r["hash_route_gas"]) == stir["old_gas_" + fork], "E5 %s %s: the hash route is not STIR's old figure" % (cfg, fork))
        need((r["inside_measured_range"] == "yes") == (side == "inside"), "E5 %s %s: old range flag" % (cfg, fork))
        need(r["breakeven_public_inputs"] == ("%.0f" % x if x is not None else ""), "E5 %s %s: old crossing" % (cfg, fork))
    out = []
    old_fork = {"cancun": "cancun", "prague": "prague", "7976": None}
    for cfg in sorted({m["config"] for m in model}):
        here = {m["proto"]: m for m in model if m["config"] == cfg}
        for rule in RULES:
            ys = [p["tx_" + rule] for p in pairing]
            hp = "stir"
            x, side = crossing(xs, ys, here[hp]["tx_" + rule])
            o = old.get((cfg, old_fork[rule])) if old_fork[rule] else None
            out.append({
                "config": cfg, "rule": rule, "hash_route_proto": hp,
                "hash_route_is_gas_winner": int(here[hp]["gas_winner_" + rule] == hp),
                "hash_route_tx": here[hp]["tx_" + rule],
                "pairing_tx_at_1": ys[0], "pairing_tx_at_512": ys[-1],
                "breakeven_public_inputs": "%.0f" % x if x is not None else "",
                "breakeven_exact": "%.2f" % x if x is not None else "",
                "inside_measured_range": "yes" if side == "inside" else "no",
                "side": side,
                "old_hash_route_gas": o["hash_route_gas"] if o else "",
                "old_breakeven_public_inputs": o["breakeven_public_inputs"] if o else "",
                "old_inside_measured_range": o["inside_measured_range"] if o else "",
                "hash_route_source": SRC_COUNTERS + "; exec " + SRC_EXEC_LAW,
                "pairing_route_source": SRC_EXEC_EVM + "; linear interpolation between measured points",
            })
    return out, old


BREAKEVEN_COLS = ["config", "rule", "hash_route_proto", "hash_route_is_gas_winner", "hash_route_tx",
                  "pairing_tx_at_1", "pairing_tx_at_512", "breakeven_public_inputs", "breakeven_exact",
                  "inside_measured_range", "side", "old_hash_route_gas", "old_breakeven_public_inputs",
                  "old_inside_measured_range", "hash_route_source", "pairing_route_source"]


# ---------------------------------------------------------------------------------------------
# Small helpers for the report
# ---------------------------------------------------------------------------------------------
def mmm(xs):
    return min(xs), statistics.median(xs), max(xs)


def table(head, rows, align=None):
    align = align or ["---"] + ["---:"] * (len(head) - 1)
    out = ["| " + " | ".join(head) + " |", "| " + " | ".join(align) + " |"]
    for r in rows:
        out.append("| " + " | ".join(str(c) for c in r) + " |")
    return out


def bind_stats(rows):
    ratio = [r["exec"] / r["calldata_std"] for r in rows]
    return {
        "n": len(rows),
        "bp": sum(r["floor_binds_prague"] for r in rows),
        "b7": sum(r["floor_binds_7976"] for r in rows),
        "ratio": mmm(ratio),
        "s23": mmm([r["slack_7623"] for r in rows]),
        "s76": mmm([r["slack_7976"] for r in rows]),
        # by what factor the execution would have to be larger for the floor to stop binding
        "m23": mmm([(r["floor_7623"] - r["calldata_std"]) / r["exec"] for r in rows]),
        "m76": mmm([(r["floor_7976"] - r["calldata_std"]) / r["exec"] for r in rows]),
    }


def pareto(pts):
    """e11_report.py's frontier: sort by prover time, keep a point only if it is strictly cheaper."""
    best = []
    for p in sorted(pts):
        if not best or p[1] < best[-1][1] - 1e-9:
            best.append(p)
    return best


def pct(a, b):
    return 100.0 * (1.0 - a / b)


# ---------------------------------------------------------------------------------------------
def main():
    for rel in IN.values():
        need((ROOT / rel).is_file(), "missing input %s" % rel)

    model = load_model()
    e9, e9_cols, e9_quirk = load_points("e9")
    e11, e11_cols, e11_quirk = load_points("e11")
    e4 = load_e4()
    pairing = load_pairing()
    be, be_old = breakeven(model, pairing)
    need(len(model) == 27 and len(e9) == 132 and len(e11) == 336, "row counts")

    # ---- invariants that must hold on every row of every table --------------------------------
    everything = [("MODEL", model), ("E9", e9), ("E11", e11), ("E4", e4), ("E5 pairing", pairing)]
    checked = 0
    for name, rows in everything:
        for r in rows:
            need(r["tx_prague"] >= r["tx_cancun"], "%s: tx_prague < tx_cancun" % name)
            need(r["tx_7976"] >= r["tx_prague"], "%s: tx_7976 < tx_prague" % name)
            need(r["tx_cancun"] == BASE + r["calldata_std"] + r["exec"], "%s: tx_cancun" % name)
            # against the additive figure the correct one can only be lower, once the 21000 is set aside
            need(r["tx_prague"] <= r["floor_7623"] + r["exec"] + BASE, "%s: tx_prague above additive" % name)
            need(r["tx_7976"] <= r["floor_7976"] + r["exec"] + BASE, "%s: tx_7976 above additive" % name)
            checked += 1
    for r in model:
        need(r["tx_cancun"] == r["old_gas_cancun"] + BASE, "MODEL cancun")
        need(r["tx_prague"] <= r["old_gas_prague"] + BASE, "MODEL prague")
        need(r["tx_7976"] <= r["old_gas_glamsterdam"] + BASE, "MODEL 7976")
    stored_prague_low = {}
    for name, rows in (("E9", e9), ("E11", e11)):
        for r in rows:
            need(r["tx_cancun"] == int(r["old_gas_cancun"]) + BASE, name + " cancun")
            need(r["tx_7976"] <= int(r["old_gas_glamsterdam"]) + BASE, name + " 7976")
        stored_prague_low[name] = sum(r["tx_prague"] > int(r["old_gas_prague"]) + BASE for r in rows)

    R = []                                         # the report, line by line
    add = R.append

    def para(*lines):
        R.extend(lines)
        R.append("")

    # =============================================================================================
    para("# Calldata floors priced as the EIPs state them: old figures against new",
         "",
         "Generated by `python3 harness/floor_fix.py` from the tables already in this repository. Nothing was",
         "re-measured and no old file was changed. Every number below is computed by that script from",
         "the inputs listed at the end; rerun it to reproduce this file byte for byte.")

    para("## 0. The error, the rules, and the conventions used here",
         "",
         "The old collectors priced a floor as a surcharge: `gas = floor price per byte x bytes + execution`.",
         "The EIPs (read at eips.ethereum.org on 2026-12-20) make the floor an alternative:",
         "",
         "| rule | name in the repo | status | transaction gas |",
         "| --- | --- | --- | --- |",
         "| before EIP-7623 | `cancun` | in force before Prague | `21000 + 4*tokens + exec` |",
         "| EIP-7623 | `prague` | Final | `21000 + max(4*tokens + exec, 10*tokens)` |",
         "| EIP-7976 | `glamsterdam`, \"scheduled floor\" | Last Call | `21000 + max(4*tokens + exec, 16*floor_tokens)` |",
         "",
         "`tokens = zero + 4*nonzero`, so `4*tokens = 16*nonzero + 4*zero` (called `calldata_std` below) and",
         "`10*tokens = 40*nonzero + 10*zero` (`floor_7623`). `floor_tokens = 4*(zero + nonzero)`, so",
         "`16*floor_tokens = 64*bytes` (`floor_7976`). EIP-7825 caps the gas limit of one transaction at",
         "2^24 = 16,777,216; the limit must cover all of the gas used, so the figure compared with the cap",
         "includes the 21000.",
         "",
         "When a floor binds, execution is free up to the slack `floor - (calldata_std + exec)`.",
         "",
         "Both floor EIPs also make a transaction invalid when its gas limit is below `21000 + floor`. Together with the cap this bounds",
         "the calldata of one transaction whatever it executes: under EIP-7976, `21000 + 64 x bytes <= 16,777,216` gives at most",
         "**%s bytes**; under EIP-7623, `21000 + 10 x tokens <= 16,777,216` gives at most %s tokens (%s bytes if none is zero)."
         % (n((CAP - BASE) // 64), n((CAP - BASE) // 10), n((CAP - BASE) // 40)),
         "",
         "Conventions in this report:",
         "",
         "- **old** figures are the ones stored in the old tables. None of them includes the 21000.",
         "- **new** figures (`tx_cancun`, `tx_prague`, `tx_7976`) are whole-transaction gas and include the 21000.",
         "- `exec` is the old Cancun figure minus `calldata_std`. For the hash route it is the four-term law of E4",
         "  (%s a verifier hash, %s a folded element, %s a calldata word of bytes/32) applied to measured counters:" % (P_HASH, P_FOLD, P_WORD),
         "  **modelled**, as in the old files. WHIR's is an **estimate** (the law was not calibrated on its sumcheck).",
         "  For the pairing route (E5) and the 20 shapes of E4 it was read from the EVM: **measured**.",
         "- bytes, zero bytes, verifier hashes and folded elements are **measured** counters throughout.",
         "- Execution gas is taken to be the same under the three rules, as the old files did.")

    summary_at = len(R)                            # the summary is written last and placed here

    # ---------------------------------------------------------------------------------------------
    # numbers used in more than one place
    sf = [r for r in model if r["proto"] in ("stir", "fri")]
    wh = [r for r in model if r["proto"] == "whir"]
    S = {"MODEL, STIR and FRI (18 pairs)": bind_stats(sf), "MODEL, WHIR (9 pairs, estimate)": bind_stats(wh),
         "E9 (132 points)": bind_stats(e9), "E11 (336 points)": bind_stats(e11),
         "E4 (20 shapes, exec measured)": bind_stats(e4), "E5 pairing route (12 rows, exec measured)": bind_stats(pairing)}

    # =============================================================================================
    # (a) MODEL
    # =============================================================================================
    add("## 1. MODEL: nine configurations, three rules, three protocols")
    add("")
    add("Source of the counters: `results/workstation/E1/E1_all.csv` (STIR, FRI) and `E2/E2_all.csv` (WHIR), medians over")
    add("the repetitions as `model.py` takes them; folded elements from `SHAPES.json`. The script first recomputes all 81")
    add("stored figures of `MODEL.csv` with `model.py`'s own formula and stops unless every one comes back exactly.")
    add("Old figures exclude the 21000; new ones include it. `change` compares new with old + 21000, so that it shows")
    add("the pricing error alone.")
    add("")
    for p in ("stir", "fri", "whir"):
        add("**%s**%s" % (p.upper(), " (execution is an estimate, see section 0)" if p == "whir" else ""))
        add("")
        rows = []
        for r in [m for m in model if m["proto"] == p]:
            rows.append([r["config"], n(r["bytes"]), n(r["zero"]), n(r["exec"]),
                         n(r["old_gas_cancun"]), n(r["tx_cancun"]),
                         n(r["old_gas_prague"]), n(r["tx_prague"]),
                         "%+.1f%%" % (100 * (r["tx_prague"] / (r["old_gas_prague"] + BASE) - 1)),
                         n(r["old_gas_glamsterdam"]), n(r["tx_7976"]),
                         "%+.1f%%" % (100 * (r["tx_7976"] / (r["old_gas_glamsterdam"] + BASE) - 1))])
        R.extend(table(["config", "bytes", "zero", "exec", "old cancun", "new tx_cancun", "old prague", "new tx_prague",
                        "change", "old glamsterdam", "new tx_7976", "change"], rows))
        add("")
    para("Over the 27 pairs the additive pricing overstated Prague by %.1f to %.1f percent of the correct figure and"
         % (min(100 * ((r["old_gas_prague"] + BASE) / r["tx_prague"] - 1) for r in model),
            max(100 * ((r["old_gas_prague"] + BASE) / r["tx_prague"] - 1) for r in model)),
         "EIP-7976 by %.1f to %.1f percent (old + 21000 against new). Cancun is unchanged apart from the 21000."
         % (min(100 * ((r["old_gas_glamsterdam"] + BASE) / r["tx_7976"] - 1) for r in model),
            max(100 * ((r["old_gas_glamsterdam"] + BASE) / r["tx_7976"] - 1) for r in model)))

    add("**Which protocol is cheapest.** Ranking by transaction gas, cheapest first; old ranking from `MODEL.csv`.")
    add("")
    rows = []
    rank_changes = 0
    winner_changes = 0
    for cfg in sorted({m["config"] for m in model}):
        here = [m for m in model if m["config"] == cfg]
        cells = [cfg]
        for rule, oldkey in (("cancun", "old_gas_cancun"), ("prague", "old_gas_prague"), ("7976", "old_gas_glamsterdam")):
            o = " < ".join(m["proto"] for m in sorted(here, key=lambda m: m[oldkey]))
            nw = " < ".join(m["proto"] for m in sorted(here, key=lambda m: m["tx_" + rule]))
            rank_changes += o != nw
            winner_changes += o.split(" < ")[0] != nw.split(" < ")[0]
            lo, hi = min(m["tx_" + rule] for m in here), max(m["tx_" + rule] for m in here)
            olo, ohi = min(m[oldkey] for m in here), max(m[oldkey] for m in here)
            cells += [o, nw + (" **(changed)**" if o != nw else ""), "%.1f -> %.1f" % (pct(olo, ohi), pct(lo, hi))]
        rows.append(cells)
    R.extend(table(["config", "old cancun", "new cancun", "saving % old -> new", "old prague", "new prague",
                    "saving % old -> new", "old glamsterdam", "new 7976", "saving % old -> new"], rows,
                   ["---"] * 10))
    add("")
    win = collections.Counter((r["gas_winner_cancun"], r["gas_winner_prague"], r["gas_winner_7976"]) for r in model)
    need(set(win) == {("stir", "stir", "stir")}, "the narrative below assumes STIR is cheapest everywhere")
    cpu = {}
    for cfg in sorted({m["config"] for m in model}):
        here = {m["proto"]: m for m in model if m["config"] == cfg}
        cpu[cfg] = min(("stir", "fri"), key=lambda p: float(here[p]["vtime_ms"]))
    need(set(cpu.values()) == {"fri"}, "the narrative below assumes FRI has the faster verifier everywhere")
    need(winner_changes == 0 and rank_changes == 0, "the narrative below assumes no ranking changes")
    sav = {}
    for rule, oldkey in (("cancun", "old_gas_cancun"), ("prague", "old_gas_prague"), ("7976", "old_gas_glamsterdam")):
        o, nw = [], []
        for cfg in sorted({m["config"] for m in model}):
            here = [m for m in model if m["config"] == cfg]
            o.append(pct(min(m[oldkey] for m in here), max(m[oldkey] for m in here)))
            nw.append(pct(min(m["tx_" + rule] for m in here), max(m["tx_" + rule] for m in here)))
        sav[rule] = (min(o), max(o), min(nw), max(nw))
    para("STIR is the cheapest of the three in all 9 configurations under all three rules, as before, and the full order of the three",
         "is the same as in `MODEL.csv` in all 27 configuration and rule combinations (FRI ahead of WHIR at d18_rate2 and d18_rate3 under",
         "Cancun only; WHIR ahead of FRI everywhere else). \"saving\" is `model.py`'s `gas_saving_pct`, 100 x (1 - cheapest / dearest):",
         "Cancun %.1f to %.1f percent (old %.1f to %.1f), Prague %.1f to %.1f (old %.1f to %.1f), EIP-7976 %.1f to %.1f (old %.1f to %.1f)."
         % (sav["cancun"][2], sav["cancun"][3], sav["cancun"][0], sav["cancun"][1], sav["prague"][2], sav["prague"][3], sav["prague"][0], sav["prague"][1],
            sav["7976"][2], sav["7976"][3], sav["7976"][0], sav["7976"][1]),
         "The verifier-time winner inside one codebase is FRI in all 9 configurations, so the gas order and the CPU order",
         "of STIR and FRI still disagree in 9 of 9 configurations under each rule (`orderings_disagree` stays `yes` in 27 of 27 rows).")

    add("**EIP-7825 cap (16,777,216), per (configuration, protocol).**")
    add("")
    old_over = {f: [(r["config"], r["proto"]) for r in model if f in r["old_over_tx_cap"].split()] for f in ("cancun", "prague", "glamsterdam")}
    new_over = {rule: [(r["config"], r["proto"], r["tx_" + rule]) for r in model if r["over_cap_" + rule]] for rule in RULES}
    rows = []
    for rule, f in (("cancun", "cancun"), ("prague", "prague"), ("7976", "glamsterdam")):
        rows.append([RULE_NAME[rule],
                     ", ".join("%s %s" % x for x in old_over[f]) or "none",
                     ", ".join("%s %s (%s, %s over)" % (c, p, n(t), n(t - CAP)) for c, p, t in new_over[rule]) or "none"])
    R.extend(table(["rule", "old: pairs over the cap", "new: pairs over the cap"], rows, ["---"] * 3))
    add("")
    need(old_over["glamsterdam"] == [("d20_rate1", "fri"), ("d22_rate1", "fri")], "old cap claim")
    need([x[:2] for x in new_over["7976"]] == [("d22_rate1", "fri")] and not new_over["cancun"] and not new_over["prague"], "new cap narrative")
    d20 = [r for r in model if r["config"] == "d20_rate1" and r["proto"] == "fri"][0]
    d22 = [r for r in model if r["config"] == "d22_rate1" and r["proto"] == "fri"][0]
    para("Old claim: \"FRI exceeds the cap in two configurations under the scheduled floor\" (d20_rate1 at %s and d22_rate1 at %s)."
         % (n(d20["old_gas_glamsterdam"]), n(d22["old_gas_glamsterdam"])),
         "Correct: **one** configuration. FRI at d20_rate1 costs %s, which is %.1f percent of the cap and fits. FRI at d22_rate1"
         % (n(d20["tx_7976"]), 100 * d20["tx_7976"] / CAP),
         "costs %s = 21000 + 64 x %s, over the cap by %s gas (%.2f percent): a proof %s bytes shorter (%.2f percent of it)"
         % (n(d22["tx_7976"]), n(d22["bytes"]), n(d22["tx_7976"] - CAP), 100 * (d22["tx_7976"] - CAP) / CAP,
            n(-(-(d22["tx_7976"] - CAP) // 64)), 100 * (-(-(d22["tx_7976"] - CAP) // 64)) / d22["bytes"]),
         "would fit.",
         "No pair exceeds the cap under Cancun or Prague, old or new.")

    # =============================================================================================
    # (b) where the floor binds
    # =============================================================================================
    add("## 2. Where the floor binds")
    add("")
    rows = []
    for name, s in S.items():
        rows.append([name, "%d / %d" % (s["bp"], s["n"]), "%d / %d" % (s["b7"], s["n"]),
                     "%.3f / %.3f / %.3f" % s["ratio"],
                     "%s / %s / %s" % tuple(n(x) for x in s["s23"]),
                     "%s / %s / %s" % tuple(n(x) for x in s["s76"])])
    R.extend(table(["data set", "floor binds, Prague", "floor binds, EIP-7976", "exec / calldata_std (min / median / max)",
                    "slack_7623 (min / median / max)", "slack_7976 (min / median / max)"], rows))
    add("")
    for k in ("MODEL, STIR and FRI (18 pairs)", "MODEL, WHIR (9 pairs, estimate)", "E9 (132 points)", "E11 (336 points)", "E4 (20 shapes, exec measured)"):
        need(S[k]["bp"] == S[k]["n"] and S[k]["b7"] == S[k]["n"], "narrative assumes the floor binds everywhere on the hash route: " + k)
    need(S["E5 pairing route (12 rows, exec measured)"]["bp"] == 0 and S["E5 pairing route (12 rows, exec measured)"]["b7"] == 0, "narrative assumes no floor on the pairing route")
    hash_rows = model + e9 + e11 + e4
    thr = mmm([(r["floor_7976"] - r["calldata_std"]) / r["calldata_std"] for r in hash_rows])
    need(all(r["tx_7976"] == BASE + r["floor_7976"] and r["tx_prague"] == BASE + r["floor_7623"] for r in hash_rows), "floor figures on the hash route")
    para("A floor binds when `exec < floor - calldata_std`. Because `floor_7623 = 2.5 x calldata_std` exactly, the Prague floor",
         "binds exactly when `exec / calldata_std < 1.5`. The EIP-7976 floor binds when `exec < 64 x bytes - calldata_std`, which for",
         "the hash-route payloads here is %.2f to %.2f times `calldata_std` (it depends on the zero-byte share)." % (thr[0], thr[2]))
    para("**Is \"under EIP-7976 the transaction gas of every measured configuration equals 21000 + 64 x bytes\" true?**",
         "**Yes for every hash-based verification in the repository**: all 18 MODEL pairs of STIR and FRI (and the 9 WHIR estimates),",
         "all 132 E9 points, all 336 E11 points, and all 20 shapes of E4 whose execution gas was measured on the EVM. For each of",
         "them `tx_7976 = 21000 + 64 x bytes` exactly; the hash count, the folding arithmetic and the zero-byte share do not enter.",
         "Under Prague the same rows cost exactly `21000 + 40 x nonzero + 10 x zero`.",
         "A consequence for what is measured and what is modelled: on these rows the two floor figures are functions of measured",
         "byte counts and consensus constants only. The four-term law no longer enters the figure; it enters only the verdict that the",
         "floor binds (next paragraph). The Cancun figure is modelled exactly as before.",
         "**Exceptions: the 12 pairing-route transactions of E5**, which are not hash-based verifications: their execution is",
         "%.1f to %.1f times their calldata, no floor binds, and they cost `21000 + calldata_std + exec` under all three rules."
         % (S["E5 pairing route (12 rows, exec measured)"]["ratio"][0], S["E5 pairing route (12 rows, exec measured)"]["ratio"][2]))
    # how firm the verdicts are, given that exec is modelled
    e4err = [abs(float(r["exec_law_error_pct"])) for r in e4]
    worst = max(e4err)
    e4lo = min(e4, key=lambda r: float(r["exec_law_error_pct"]))       # where the law under-predicts most
    e4hi = max(e4, key=lambda r: float(r["exec_law_error_pct"]))       # where it over-predicts most
    need(e4lo["bytes"] == max(r["bytes"] for r in e4), "the narrative says the law under-predicts most at the largest shape")

    def is_thin(r):
        return (r["floor_7623"] - r["calldata_std"]) / r["exec"] < 1 + worst / 100.0
    thin = {name: [r for r in rows if is_thin(r)] for name, rows in (("SF", sf), ("WHIR", wh), ("E9", e9), ("E11", e11))}
    thin_e11 = collections.Counter((r["proto"], r["_"]["folding"]) for r in thin["E11"])
    rows = []
    for name in ("MODEL, STIR and FRI (18 pairs)", "MODEL, WHIR (9 pairs, estimate)", "E9 (132 points)", "E11 (336 points)", "E4 (20 shapes, exec measured)"):
        s = S[name]
        rows.append([name, "%.2f / %.2f / %.2f" % s["m23"], "%.2f / %.2f / %.2f" % s["m76"]])
    add("**How firm these verdicts are.** `exec` on the hash route is modelled. Against the 20 measured shapes of E4 the law's")
    add("execution figure is off by a median %.1f percent and at worst %.1f percent in absolute value (computed here from"
        % (statistics.median(e4err), worst))
    add("`20261218-e4-shapes.csv`); signed, law minus measured runs from %s percent at the largest shape (`%s`, %s bytes), where the law"
        % (e4lo["exec_law_error_pct"], e4lo["shape"], n(e4lo["bytes"])))
    add("under-predicts, to +%s percent (`%s`, %s bytes). The table gives the factor by which execution would have to exceed the figure"
        % (e4hi["exec_law_error_pct"], e4hi["shape"], n(e4hi["bytes"])))
    add("used here for the floor to stop binding (for E4 the figure used is the measured one, so its row is the measured margin).")
    add("")
    R.extend(table(["data set", "Prague: factor to unbind (min / median / max)", "EIP-7976: factor to unbind (min / median / max)"], rows))
    add("")
    para("The EIP-7976 verdict is robust: execution would have to be at least %.2f times the modelled figure anywhere, far outside the"
         % min(S[k]["m76"][0] for k in S if not k.startswith("E5")),
         "law's error. The Prague verdict is thinner: a point whose factor is below 1 + %.1f percent = %.3f could flip inside the law's"
         % (worst, 1 + worst / 100.0),
         "worst observed error. That is the case for %d of the 18 STIR and FRI pairs of MODEL, %d of the 9 WHIR estimates, %d of 132 E9 points"
         % (len(thin["SF"]), len(thin["WHIR"]), len(thin["E9"])),
         "and %d of 336 E11 points (%s). The largest E11 payload is %s bytes, beyond the largest shape E4 measured (%s bytes)."
         % (len(thin["E11"]), "; ".join("%s folding %d: %d" % (k + (v,)) for k, v in sorted(thin_e11.items())),
            n(max(r["_"]["bytes"] for r in e11)), n(max(r["bytes"] for r in e4))),
         "If the true execution of such a point were high enough to leave the floor, its transaction would cost `21000 + calldata_std +",
         "exec`, which is then more than the floor figure reported here. So every Prague figure of this report is exact if the floor",
         "binds and a lower bound otherwise. In E4, where execution was measured, the Prague floor binds in 20 of 20 shapes.")

    # =============================================================================================
    # (c) E9
    # =============================================================================================
    add("## 3. E9: what grinding buys")
    add("")
    curves = collections.defaultdict(dict)
    for r in e9:
        curves[(r["_"]["deg"], r["_"]["rate"], r["proto"])][r["_"]["g"]] = r
    need(len(curves) == 18, "E9 should hold 18 curves")
    steps = sum(len(d) - 1 for d in curves.values())
    views = [("old, 64 x bytes + exec (the headline)", lambda r: r["_"]["old_glam"]),
             ("new, Cancun", lambda r: r["tx_cancun"]),
             ("new, Prague", lambda r: r["tx_prague"]),
             ("new, EIP-7976", lambda r: r["tx_7976"])]
    rows = []
    e9sum = {}
    for name, f in views:
        up = eq = 0
        for d in curves.values():
            gs = sorted(d)
            for a, b in zip(gs[:-1], gs[1:]):
                up += f(d[b]) > f(d[a])
                eq += f(d[b]) == f(d[a])
        cut = [pct(f(d[20]), f(d[0])) for d in curves.values()]
        more = [pct(f(d[max(d)]), f(d[20])) for d in curves.values()]
        over = sorted(k for k, d in curves.items() if any(f(r) > CAP for r in d.values()))
        over_all = sorted(k for k, d in curves.items() if all(f(r) > CAP for r in d.values()))
        e9sum[name] = dict(up=up, eq=eq, cut=cut, more=more, over=over, over_all=over_all)
        rows.append([name, "%d / %d" % (up, steps), "%d" % eq, "%.1f to %.1f" % (min(cut), max(cut)), "%.1f" % statistics.median(cut),
                     "%.1f to %.1f" % (min(more), max(more))])
    R.extend(table(["pricing", "steps where gas rises", "steps where gas is equal", "saving at 20 bits, percent (min to max over 18 curves)",
                    "median", "further saving from 20 bits to the last measured point, percent"], rows))
    add("")
    o = e9sum["old, 64 x bytes + exec (the headline)"]
    need("%.1f to %.1f" % (min(o["cut"]), max(o["cut"])) == "13.9 to 16.8" and o["up"] == 0 and steps == 114, "old E9 headline does not come back")
    for name in ("new, Cancun", "new, Prague", "new, EIP-7976"):
        need(e9sum[name]["up"] == 0, "narrative assumes gas is still monotone: " + name)
    c7, cp, cc = e9sum["new, EIP-7976"], e9sum["new, Prague"], e9sum["new, Cancun"]
    para("Old headline: \"gas falls 13.9 to 16.8 percent by 20 bits\" (priced as 64 x bytes + execution); it comes back from the old column.",
         "Correct: by 20 bits the transaction gas falls **%.1f to %.1f percent under EIP-7976**, %.1f to %.1f percent under Prague and"
         % (min(c7["cut"]), max(c7["cut"]), min(cp["cut"]), max(cp["cut"])),
         "%.1f to %.1f percent under Cancun. The headline barely moves: grinding removes queries, a query's bytes and its execution fall"
         % (min(cc["cut"]), max(cc["cut"])),
         "together, and under a binding floor the saving is the saving in calldata alone (the 21000 dilutes it slightly).",
         "**Gas is still monotone**: it rises in 0 of %d steps under each of the three rules (and is never equal between two levels)." % steps
         if max(c7["eq"], cp["eq"], cc["eq"]) == 0 else
         "**Gas is still monotone** (never rises in %d steps under each of the three rules; equal in %d / %d / %d steps under Cancun / Prague / EIP-7976)."
         % (steps, cc["eq"], cp["eq"], c7["eq"]))
    add("Saving against 0 bits at each grinding level, percent, min / median / max over the curves that hold the level:")
    add("")
    rows = []
    for g in sorted({g for d in curves.values() for g in d} - {0}):
        have = [d for d in curves.values() if g in d]
        cells = [g, len(have)]
        for name, f in views:
            c = mmm([pct(f(d[g]), f(d[0])) for d in have])
            cells.append("%.1f / %.1f / %.1f" % c)
        rows.append(cells)
    R.extend(table(["bits", "curves"] + [v[0] for v in views], rows, ["---:"] * 6))
    add("")
    add("Per curve, 0 and 20 bits and the last measured point (transaction gas, new rules):")
    add("")
    rows = []
    for k in sorted(curves):
        d = curves[k]
        gm = max(d)
        rows.append(["d%d_r%d %s" % k,
                     n(d[0]["tx_cancun"]), n(d[20]["tx_cancun"]), "%.1f" % pct(d[20]["tx_cancun"], d[0]["tx_cancun"]),
                     n(d[0]["tx_prague"]), n(d[20]["tx_prague"]), "%.1f" % pct(d[20]["tx_prague"], d[0]["tx_prague"]),
                     n(d[0]["tx_7976"]), n(d[20]["tx_7976"]), "%.1f" % pct(d[20]["tx_7976"], d[0]["tx_7976"]),
                     "%.1f" % pct(d[20]["_"]["old_glam"], d[0]["_"]["old_glam"]),
                     "%d: %s" % (gm, n(d[gm]["tx_7976"]))])
    R.extend(table(["curve", "cancun g=0", "cancun g=20", "cut %", "prague g=0", "prague g=20", "cut %", "7976 g=0", "7976 g=20",
                    "cut %", "old cut % (64B+exec)", "7976 at last g"], rows))
    add("")
    add("**The cap along the grinding axis.**")
    add("")
    rows = []
    for name, f in views:
        cells = []
        for k in e9sum[name]["over"]:
            d = curves[k]
            cells.append("d%d_r%d %s: over at g = %s; under at g = %s" % (
                k + (" ".join(str(g) for g in sorted(d) if f(d[g]) > CAP),
                     " ".join(str(g) for g in sorted(d) if f(d[g]) <= CAP) or "none")))
        rows.append([name, "<br>".join(cells) or "no curve is over the cap at any level"])
    R.extend(table(["pricing", "curves with a point over the cap"], rows, ["---", "---"]))
    add("")
    need(o["over_all"] == [(20, 1, "fri"), (22, 1, "fri")], "old E9 cap claim does not come back")
    need(c7["over"] == [(22, 1, "fri")] and c7["over_all"] == [], "new E9 cap narrative")
    d = curves[(22, 1, "fri")]
    first_under = min(g for g in d if d[g]["tx_7976"] <= CAP)
    para("Old claim: \"the two FRI configurations that exceed the cap exceed it at every bit count measured\". Correct under EIP-7976:",
         "FRI at d20_r1 is under the cap at every level, including 0 bits (%s). FRI at d22_r1 is over at 0 to %d bits and **under at %d bits**"
         % (n(curves[(20, 1, "fri")][0]["tx_7976"]), max(g for g in d if d[g]["tx_7976"] > CAP), first_under),
         "(%s, %.1f percent of the cap). So grinding alone does bring the one over-cap configuration under the cap; the price is the"
         % (n(d[first_under]["tx_7976"]), 100 * d[first_under]["tx_7976"] / CAP),
         "proving time of that level (%s s at %d bits against %s s at 20 bits, as measured in E9)."
         % (d[first_under]["prover_s"], first_under, d[20]["prover_s"]))

    # =============================================================================================
    # (d) E11
    # =============================================================================================
    add("## 4. E11: the surface over degree, rate, folding and grinding")
    add("")
    add("### 4.1 Which folding factor each objective picks (slice at 20 bits of grinding, 18 pairs)")
    add("")
    add("Method of `e11_report.py`, kept: per (protocol, degree, rate) at g = 20, over the protocol's own folding factor, pick the")
    add("folding that minimises verifier hashes (`k_hash`), bytes (`k_bytes`) and gas (`k_gas`). The cost of choosing by hashes is")
    add("gas(k_hash) / gas(k_gas). `k` is the `folding` column: `--fk` for FRI (2 to 32), `--sk` for STIR (4 to 64). No minimum is tied.")
    add("")
    gviews = [("old", lambda r: r["_"]["old_glam"]), ("cancun", lambda r: r["tx_cancun"]),
              ("prague", lambda r: r["tx_prague"]), ("7976", lambda r: r["tx_7976"])]
    inv = {}                                   # (proto, deg, rate) -> dict
    ties = 0
    for proto in ("fri", "stir"):
        by = collections.defaultdict(dict)
        for r in e11:
            if r["proto"] == proto and r["_"]["g"] == 20:
                by[(r["_"]["deg"], r["_"]["rate"])][r["_"]["folding"]] = r
        for key in sorted(by):
            d = by[key]
            need(len(d) >= 3, "fewer than three folding factors at %s %s" % (proto, key))
            e = {"n": len(d), "ks": sorted(d),
                 "kH": min(d, key=lambda k: d[k]["_"]["vhash"]), "kB": min(d, key=lambda k: d[k]["_"]["bytes"])}
            ties += sum(1 for k in d if d[k]["_"]["vhash"] == d[e["kH"]]["_"]["vhash"]) > 1
            ties += sum(1 for k in d if d[k]["_"]["bytes"] == d[e["kB"]]["_"]["bytes"]) > 1
            for name, f in gviews:
                kG = min(d, key=lambda k: f(d[k]))
                ties += sum(1 for k in d if f(d[k]) == f(d[kG])) > 1
                e[name] = {"kG": kG, "rH": f(d[e["kH"]]) / f(d[kG]), "rB": f(d[e["kB"]]) / f(d[kG])}
            inv[(proto,) + key] = e
    need(len(inv) == 18, "E11 should give 18 pairs at g = 20")
    need(ties == 0, "a minimum is tied; the choice of folding factor would depend on row order")
    rows = []
    for (proto, deg, rate), e in inv.items():
        rows.append(["%s d%d_rate%d" % (proto, deg, rate), e["kH"], e["kB"]] +
                    [e[v]["kG"] for v, _ in gviews] + ["%.2fx" % e[v]["rH"] for v, _ in gviews])
    R.extend(table(["pair", "k_hash", "k_bytes", "k_gas old", "k_gas cancun", "k_gas prague", "k_gas 7976",
                    "hash choice costs: old", "cancun", "prague", "7976"], rows))
    add("")
    rows = []
    isum = {}
    for v, _ in gviews:
        s = {}
        for proto in ("fri", "stir"):
            es = [e for k, e in inv.items() if k[0] == proto]
            s[proto] = (sum(e["kH"] != e[v]["kG"] for e in es), max(e[v]["rH"] for e in es),
                        sum(e["kB"] != e[v]["kG"] for e in es), max(e[v]["rB"] for e in es))
        isum[v] = s
        rows.append([{"old": "old, 64 x bytes + exec", "cancun": "new, Cancun", "prague": "new, Prague", "7976": "new, EIP-7976"}[v],
                     "%d / 18" % (s["fri"][0] + s["stir"][0]),
                     "%d / 9, up to %.2fx" % s["fri"][:2], "%d / 9, up to %.2fx" % s["stir"][:2],
                     "%d / 18" % (s["fri"][2] + s["stir"][2]),
                     "%d / 9, up to %.3fx" % s["fri"][2:], "%d / 9, up to %.3fx" % s["stir"][2:]])
    R.extend(table(["pricing", "hash-optimal != gas-optimal", "FRI", "STIR", "byte-optimal != gas-optimal", "FRI", "STIR"], rows))
    add("")
    interior = {v: sum(e["ks"][0] < e[v]["kG"] < e["ks"][-1] for e in inv.values()) for v, _ in gviews}
    hash_at_end = sum(e["kH"] == e["ks"][-1] for e in inv.values())
    so = isum["old"]
    need(so["fri"][0] + so["stir"][0] == 17 and "%.2f %.2f" % (so["fri"][1], so["stir"][1]) == "1.43 2.11" and so["fri"][2] + so["stir"][2] == 2,
         "old E11 headline does not come back")
    s7, sp, sc = isum["7976"], isum["prague"], isum["cancun"]
    need(s7["fri"][2] + s7["stir"][2] == 0, "narrative assumes byte-optimal equals gas-optimal under EIP-7976")
    para("Old headline: hash-optimal != gas-optimal in 17 / 18 pairs, costing up to 1.43x for FRI and 2.11x for STIR; byte-optimal !=",
         "gas-optimal in 2 / 18. All three come back from the old column.",
         "Correct under EIP-7976: hash-optimal != gas-optimal in **%d / 18** pairs (FRI %d / 9, STIR %d / 9), and the hash choice costs up to"
         % (s7["fri"][0] + s7["stir"][0], s7["fri"][0], s7["stir"][0]),
         "**%.2fx for FRI and %.2fx for STIR**. Byte-optimal != gas-optimal in **0 / 18**, and not by coincidence: with the floor binding"
         % (s7["fri"][1], s7["stir"][1]),
         "at every point, gas *is* 21000 + 64 x bytes, so minimising gas and minimising bytes are the same problem.",
         "Under Prague: %d / 18 (FRI up to %.2fx, STIR up to %.2fx); byte-optimal != gas-optimal in %d / 18 (gas follows `40 x nonzero + 10 x zero`,"
         % (sp["fri"][0] + sp["stir"][0], sp["fri"][1], sp["stir"][1], sp["fri"][2] + sp["stir"][2]),
         "which can order two proofs differently from their byte counts only through the zero-byte share).",
         "Under Cancun, where execution is paid: %d / 18 (FRI up to %.2fx, STIR up to %.2fx); byte-optimal != gas-optimal in %d / 18, at most %.3fx."
         % (sc["fri"][0] + sc["stir"][0], sc["fri"][1], sc["stir"][1], sc["fri"][2] + sc["stir"][2], max(sc["fri"][3], sc["stir"][3])),
         "The shape of the old finding holds: the hash count is smallest at the largest folding factor that ran in %d of 18 pairs, while gas has"
         % hash_at_end,
         "an interior minimum in %d of 18 pairs under EIP-7976, %d under Prague and %d under Cancun (old column: %d); in the remaining pairs the"
         % (interior["7976"], interior["prague"], interior["cancun"], interior["old"]),
         "gas minimum is at the largest folding factor that ran, in a pair where the reference implementation did not run the largest of the grid.")
    for v, _ in gviews:
        for k, e in inv.items():
            if not e["ks"][0] < e[v]["kG"] < e["ks"][-1]:
                need(e[v]["kG"] == e["ks"][-1] and e["n"] < 5, "a gas minimum at the edge of a complete folding grid: %s %s" % (v, k))

    add("### 4.2 The cap over the surface")
    add("")
    groups = collections.defaultdict(list)
    for r in e11:
        groups[(r["proto"], r["_"]["deg"], r["_"]["rate"])].append(r)
    rows = []
    tot = collections.Counter()
    for k in sorted(groups):
        g = groups[k]
        c = [sum(r["_"]["old_glam"] > CAP for r in g), sum(r["_"]["old_cancun"] > CAP for r in g)] + [sum(r["over_cap_" + rule] for r in g) for rule in RULES]
        for i, x in enumerate(c):
            tot[i] += x
        tot["n"] += len(g)
        rows.append(["%s d%d_rate%d" % k, len(g)] + c)
    rows.append(["**all**", tot["n"]] + [tot[i] for i in range(5)])
    R.extend(table(["protocol, degree, rate", "points", "old: 64 x bytes + exec > cap (stored `over_cap`)", "old cancun column > cap",
                    "new: tx_cancun > cap", "tx_prague > cap", "tx_7976 > cap"], rows))
    add("")
    for rule in ("cancun", "prague"):
        pts = sorted((r for r in e11 if r["over_cap_" + rule]), key=lambda r: -r["tx_" + rule])
        add("Points over the cap under %s (%d): " % (RULE_NAME[rule], len(pts)) +
            "; ".join("%s d%d_rate%d folding %d g=%d (%s)" % (r["proto"], r["_"]["deg"], r["_"]["rate"], r["_"]["folding"], r["_"]["g"], n(r["tx_" + rule])) for r in pts) + ".")
        add("")
    pts = [r for r in e11 if r["over_cap_7976"]]
    byk = collections.defaultdict(list)
    for r in pts:
        byk[(r["proto"], r["_"]["deg"], r["_"]["rate"], r["_"]["folding"])].append(r["_"]["g"])
    add("Points over the cap under EIP-7976 (%d), as protocol degree_rate folding: grinding levels: " % len(pts) +
        "; ".join("%s d%d_rate%d k=%d: g=%s" % (k + (",".join(str(g) for g in sorted(v)),)) for k, v in sorted(byk.items())) + ".")
    add("")
    # the defaults, and whether folding and grinding alone reach the cap at rate 1
    rows = []
    reach = {}
    for proto in ("fri", "stir"):
        for deg in (18, 20, 22):
            cand = [r for r in e11 if r["proto"] == proto and r["_"]["deg"] == deg]
            dflt = [r for r in cand if r["_"]["rate"] == 1 and r["_"]["fk"] == 8 and r["_"]["g"] == 20]
            need(len(dflt) == 1, "default point of %s 2^%d" % (proto, deg))
            dflt = dflt[0]
            r1 = [r for r in cand if r["_"]["rate"] == 1]
            cells = ["%s 2^%d" % (proto, deg)]
            for name, f in gviews:
                best1 = min(r1, key=f)
                under1 = sum(f(r) <= CAP for r in r1)
                reach[(proto, deg, name)] = (f(dflt) > CAP, under1, len(r1))
                cells.append("%s %s; %d / %d under; best %s (k=%d, g=%d)" % (
                    n(f(dflt)), "OVER" if f(dflt) > CAP else "under", under1, len(r1), n(f(best1)), best1["_"]["folding"], best1["_"]["g"]))
            rows.append(cells)
    add("The reference default (rate 1/2, fk = 8, 20 bits) and what folding and grinding alone can do at rate 1/2. Each cell: gas of the")
    add("default and whether it is over the cap; how many of the rate-1/2 points of that protocol and degree are under the cap; the")
    add("cheapest of them.")
    add("")
    R.extend(table(["protocol, degree", "old, 64 x bytes + exec", "new, Cancun", "new, Prague", "new, EIP-7976"], rows, ["---"] * 5))
    add("")
    need(reach[("fri", 20, "old")][0] and reach[("fri", 22, "old")][0] and reach[("fri", 20, "old")][1] == 0 and reach[("fri", 22, "old")][1] == 0,
         "old claim that no folding or grinding setting reaches the cap at rate 1 does not come back")
    need(not reach[("fri", 20, "7976")][0] and reach[("fri", 22, "7976")][0] and reach[("fri", 22, "7976")][1] > 0, "new cap narrative for the defaults")
    para("Old claims: the FRI defaults at degree 2^20 and 2^22 are over the cap, and \"no folding factor and no grinding setting reaches the cap",
         "on its own, so the rate is the parameter that decides feasibility\" (true of the old column: 0 of %d and 0 of %d rate-1/2 points under)."
         % (reach[("fri", 20, "old")][2], reach[("fri", 22, "old")][2]),
         "Correct under EIP-7976: the FRI default at 2^20 is **under** the cap; the FRI default at 2^22 is over it, and **%d of the %d** rate-1/2"
         % (reach[("fri", 22, "7976")][1], reach[("fri", 22, "7976")][2]),
         "points at 2^22 are under the cap (%s), so grinding does reach the cap without touching the rate. The stored `over_cap` flag was"
         % "; ".join("folding %d, %d bits: %s" % (r["_"]["folding"], r["_"]["g"], n(r["tx_7976"]))
                      for r in sorted((r for r in e11 if r["proto"] == "fri" and r["_"]["deg"] == 22 and r["_"]["rate"] == 1 and not r["over_cap_7976"]),
                                      key=lambda r: r["tx_7976"])),
         "set on %d of 336 points; %d are over the cap under EIP-7976, %d under Prague and %d under Cancun."
         % (tot[0], tot[4], tot[3], tot[2]))

    add("### 4.3 The effect of the rate alone on FRI (fk = 8, 20 bits)")
    add("")
    rows = []
    rate_fx = {}
    for deg in (20, 22):
        for rate in (1, 2, 3):
            r = [x for x in e11 if x["proto"] == "fri" and x["_"]["deg"] == deg and x["_"]["rate"] == rate and x["_"]["fk"] == 8 and x["_"]["g"] == 20]
            need(len(r) == 1, "FRI rate point")
            r = r[0]
            rate_fx[(deg, rate)] = r
            rows.append(["2^%d" % deg, "1/%d" % (2 ** rate), n(r["bytes"]),
                         n(r["_"]["old_glam"]) + (" OVER" if r["_"]["old_glam"] > CAP else ""),
                         n(r["tx_cancun"]) + (" OVER" if r["over_cap_cancun"] else ""),
                         n(r["tx_prague"]) + (" OVER" if r["over_cap_prague"] else ""),
                         n(r["tx_7976"]) + (" OVER" if r["over_cap_7976"] else ""),
                         "%.1f" % (100 * r["tx_7976"] / CAP), r["prover_s"]])
    R.extend(table(["degree", "rate", "bytes", "old, 64 x bytes + exec", "new tx_cancun", "new tx_prague", "new tx_7976", "7976, % of cap", "prover s"], rows))
    add("")
    a20, b20, a22, b22 = rate_fx[(20, 1)], rate_fx[(20, 2)], rate_fx[(22, 1)], rate_fx[(22, 2)]
    need((a20["_"]["old_glam"], b20["_"]["old_glam"], a22["_"]["old_glam"], b22["_"]["old_glam"]) == (17933298, 10804221, 21877157, 12965367),
         "old rate headline does not come back")
    para("Old headline: rate 1/2 -> 1/4 takes FRI from 17,933,298 to 10,804,221 at 2^20 and from 21,877,157 to 12,965,367 at 2^22, both from over",
         "the cap to under it. Correct under EIP-7976: **%s -> %s at 2^20** (%.1f -> %.1f percent of the cap; it was never over) and"
         % (n(a20["tx_7976"]), n(b20["tx_7976"]), 100 * a20["tx_7976"] / CAP, 100 * b20["tx_7976"] / CAP),
         "**%s -> %s at 2^22** (%.1f -> %.1f percent of the cap; over, then under). The rate still cuts gas by %.1f and %.1f percent"
         % (n(a22["tx_7976"]), n(b22["tx_7976"]), 100 * a22["tx_7976"] / CAP, 100 * b22["tx_7976"] / CAP,
            pct(b20["tx_7976"], a20["tx_7976"]), pct(b22["tx_7976"], a22["tx_7976"])),
         "(old: %.1f and %.1f), for %.1f and %.1f times the proving time, which is unchanged because it was measured."
         % (pct(b20["_"]["old_glam"], a20["_"]["old_glam"]), pct(b22["_"]["old_glam"], a22["_"]["old_glam"]),
            b20["_"]["prover_s"] / a20["_"]["prover_s"], b22["_"]["prover_s"] / a22["_"]["prover_s"]))

    add("One lever at a time from the reference default (rate 1/2, fk = 8, 20 bits), inside one protocol and degree: the largest cut in gas")
    add("that the rate alone, the folding factor alone and the grinding bits alone can reach, each with the other two left at the default,")
    add("and what all three together reach. Percent of the default's gas; `k` is the protocol's own folding factor.")
    add("")
    rows = []
    lever_top = collections.Counter()
    lever_top_old = collections.Counter()
    for proto in ("fri", "stir"):
        for deg in (18, 20, 22):
            cand = [r for r in e11 if r["proto"] == proto and r["_"]["deg"] == deg]
            dflt = [r for r in cand if r["_"]["rate"] == 1 and r["_"]["fk"] == 8 and r["_"]["g"] == 20][0]
            sets = {"rate": [r for r in cand if r["_"]["fk"] == 8 and r["_"]["g"] == 20],
                    "folding": [r for r in cand if r["_"]["rate"] == 1 and r["_"]["g"] == 20],
                    "grinding": [r for r in cand if r["_"]["rate"] == 1 and r["_"]["fk"] == 8],
                    "all": cand}
            cells = ["%s 2^%d" % (proto, deg), n(dflt["tx_7976"])]
            cuts, cuts_old = {}, {}
            for lever in ("rate", "folding", "grinding", "all"):
                b = min(sets[lever], key=lambda r: r["tx_7976"])
                bo = min(sets[lever], key=lambda r: r["_"]["old_glam"])
                cuts[lever] = pct(b["tx_7976"], dflt["tx_7976"])
                cuts_old[lever] = pct(bo["_"]["old_glam"], dflt["_"]["old_glam"])
                what = {"rate": "rate 1/%d" % 2 ** b["_"]["rate"], "folding": "k=%d" % b["_"]["folding"], "grinding": "g=%d" % b["_"]["g"],
                        "all": "rate 1/%d, k=%d, g=%d" % (2 ** b["_"]["rate"], b["_"]["folding"], b["_"]["g"])}[lever]
                cells.append("%.1f (%s); old %.1f" % (cuts[lever], what, pct(bo["_"]["old_glam"], dflt["_"]["old_glam"])))
            lever_top[max(("rate", "folding", "grinding"), key=lambda k: cuts[k])] += 1
            lever_top_old[max(("rate", "folding", "grinding"), key=lambda k: cuts_old[k])] += 1
            rows.append(cells)
    R.extend(table(["protocol, degree", "default tx_7976", "rate alone", "folding alone", "grinding alone", "all three"], rows, ["---", "---:", "---", "---", "---", "---"]))
    add("")
    need(lever_top["rate"] == 6 and lever_top_old["rate"] == 6, "the narrative says the rate is the largest single lever in every group")
    para("Under EIP-7976 the rate is the largest of the three single levers in %d of the 6 protocol and degree groups, as it was in the old column." % lever_top["rate"])

    add("### 4.4 Pareto count")
    add("")
    add("Axes of the old report (`e11_report.py`, `pareto`): **proving time (`prover_s`) against gas**, gas being the stored")
    add("`gas_glamsterdam` column (64 x bytes + execution), and dominance is taken **inside each (degree, protocol) group** of the six, not")
    add("across the whole surface. A point is kept if no faster-or-equal point is at least as cheap.")
    add("")
    rows = []
    par = {}
    for name, f in gviews:
        front = 0
        cells = []
        dflt_dom = 0
        for deg in (18, 20, 22):
            for proto in ("fri", "stir"):
                pts = [(r["_"]["prover_s"], f(r), "%d %d %d" % (r["_"]["rate"], r["_"]["folding"], r["_"]["g"])) for r in e11 if r["_"]["deg"] == deg and r["proto"] == proto]
                fr = pareto(pts)
                front += len(fr)
                cells.append("%d of %d" % (len(fr), len(pts)))
                dflt_dom += ("1 %d 20" % (8 if proto == "fri" else 16)) not in {p[2] for p in fr}
        par[name] = (len(e11) - front, front, dflt_dom)
        rows.append([{"old": "old, 64 x bytes + exec", "cancun": "new, Cancun", "prague": "new, Prague", "7976": "new, EIP-7976"}[name],
                     "**%d of %d**" % (len(e11) - front, len(e11)), front] + cells + ["%d of 6" % dflt_dom])
    R.extend(table(["gas axis", "dominated", "on a frontier", "2^18 fri", "2^18 stir", "2^20 fri", "2^20 stir", "2^22 fri", "2^22 stir",
                    "reference default dominated"], rows))
    add("")
    need(par["old"][0] == 251 and par["old"][2] == 2, "old Pareto headline does not come back")
    para("Old headline: 251 of 336 points dominated, the reference defaults dominated in 2 of the 6 groups; both come back from the old column.",
         "Correct: **%d of 336 dominated under EIP-7976**, %d under Prague, %d under Cancun; the reference default is dominated in %d, %d and %d of the 6 groups."
         % (par["7976"][0], par["prague"][0], par["cancun"][0], par["7976"][2], par["prague"][2], par["cancun"][2]))

    add("### 4.5 The best tuned point, and what tuning buys")
    add("")
    rows = []
    best = {}
    for name, f in gviews + [("oldc", lambda r: r["_"]["old_cancun"])]:
        b = min(e11, key=f)
        need(sum(f(r) == f(b) for r in e11) == 1, "the best point is tied: " + name)
        best[name] = b
    need(best["7976"]["_"]["bytes"] == min(r["_"]["bytes"] for r in e11) and best["cancun"] is not best["7976"], "best-point narrative")
    for name, label in (("oldc", "old cancun column"), ("old", "old, 64 x bytes + exec (\"floor\")"), ("cancun", "new, Cancun"), ("prague", "new, Prague"), ("7976", "new, EIP-7976")):
        b = best[name]
        f = dict(gviews + [("oldc", lambda r: r["_"]["old_cancun"])])[name]
        rows.append([label, n(f(b)), "%s d%d_rate%d folding %d g=%d" % (b["proto"], b["_"]["deg"], b["_"]["rate"], b["_"]["folding"], b["_"]["g"]),
                     n(b["bytes"]), n(b["vhash"]), b["prover_s"]])
    R.extend(table(["pricing", "cheapest of the 336 points", "where", "bytes", "verifier hashes", "prover s"], rows, ["---", "---:", "---", "---:", "---:", "---:"]))
    add("")
    need(best["oldc"]["_"]["old_cancun"] == 1829847 and best["old"]["_"]["old_glam"] == 4688018, "old best points do not come back")
    para("Old headline: best tuned point 1,829,847 under Cancun and 4,688,018 under the floor. Correct: **%s under Cancun** (the same point, plus"
         % n(best["cancun"]["tx_cancun"]),
         "the 21000), **%s under Prague** and **%s under EIP-7976**. %s"
         % (n(best["prague"]["tx_prague"]), n(best["7976"]["tx_7976"]),
            "The point that was cheapest under the old floor column is still the cheapest under EIP-7976 and under Prague; it is the point"
            if best["7976"] is best["old"] and best["prague"] is best["old"] else
            "The cheapest point under EIP-7976 is not the one the old floor column picked; it is the point"),
         "with the fewest bytes of the 336 (%s bytes), which is what a binding floor selects. The Cancun optimum is a different point." % n(best["7976"]["bytes"]),
         "The floor costs the best point %.2fx (EIP-7976 over Cancun; the old figures gave %.2fx)."
         % (best["7976"]["tx_7976"] / best["cancun"]["tx_cancun"], 4688018 / 1829847))
    add("\"Tuning buys N x\". The phrase does not occur in this repository, so its definition could not be read here. The ratio is")
    add("given under three explicit definitions; take the one the text used. (i) default / best inside one protocol and degree, the default")
    add("being rate 1/2, fk = 8, 20 bits; (ii) dearest / cheapest inside one protocol and degree; (iii) dearest / cheapest over the whole surface.")
    add("")
    rows = []
    buy = collections.defaultdict(list)
    for proto in ("fri", "stir"):
        for deg in (18, 20, 22):
            cand = [r for r in e11 if r["proto"] == proto and r["_"]["deg"] == deg]
            dflt = [r for r in cand if r["_"]["rate"] == 1 and r["_"]["fk"] == 8 and r["_"]["g"] == 20][0]
            cells = ["%s 2^%d" % (proto, deg)]
            for name, f in gviews:
                b, wst = min(cand, key=f), max(cand, key=f)
                buy[name].append((f(dflt) / f(b), f(wst) / f(b)))
                cells.append("%s -> %s = **%.2fx** (rate 1/%d, k=%d, g=%d); dearest/cheapest %.2fx" % (
                    n(f(dflt)), n(f(b)), f(dflt) / f(b), 2 ** b["_"]["rate"], b["_"]["folding"], b["_"]["g"], f(wst) / f(b)))
            rows.append(cells)
    cells = ["whole surface, dearest / cheapest"]
    for name, f in gviews:
        cells.append("%s / %s = %.2fx" % (n(max(f(r) for r in e11)), n(min(f(r) for r in e11)), max(f(r) for r in e11) / min(f(r) for r in e11)))
    rows.append(cells)
    R.extend(table(["protocol, degree", "old, 64 x bytes + exec", "new, Cancun", "new, Prague", "new, EIP-7976"], rows, ["---"] * 5))
    add("")
    para("By definition (i) tuning buys %.2f to %.2fx under EIP-7976 (old column: %.2f to %.2fx), %.2f to %.2fx under Prague and %.2f to %.2fx under Cancun."
         % (min(x[0] for x in buy["7976"]), max(x[0] for x in buy["7976"]), min(x[0] for x in buy["old"]), max(x[0] for x in buy["old"]),
            min(x[0] for x in buy["prague"]), max(x[0] for x in buy["prague"]), min(x[0] for x in buy["cancun"]), max(x[0] for x in buy["cancun"])))

    # =============================================================================================
    # (e) E5
    # =============================================================================================
    add("## 5. E5: the pairing route against direct verification")
    add("")
    add("The pairing route's execution gas was measured on the pinned EVM (hard fork Cancun) and its calldata counted byte by byte. The old")
    add("script printed `exec + 16/4 calldata` as the Cancun total and `exec + 40/10 calldata` as the Prague total, without the 21000.")
    add("")
    rows = []
    for r in pairing:
        rows.append([r["public_inputs"], n(r["calldata_bytes"]), n(r["zero"]), n(r["exec"]), n(r["calldata_std"]), n(r["floor_7623"]), n(r["floor_7976"]),
                     "%.1f" % (r["exec"] / r["calldata_std"]),
                     n(r["old_pairing_total_cancun"]), n(r["old_pairing_total_prague"]),
                     "%.1f" % (100 * (r["old_pairing_total_prague"] / r["old_pairing_total_cancun"] - 1)),
                     n(r["tx_cancun"]), n(r["tx_prague"]), n(r["tx_7976"])])
    R.extend(table(["public inputs", "bytes", "zero", "exec (measured)", "calldata_std", "floor_7623", "floor_7976", "exec / calldata_std",
                    "old cancun", "old prague", "old \"floor adds\" %", "new tx_cancun", "new tx_prague", "new tx_7976"], rows, ["---:"] * 14))
    add("")
    adds = [100 * (r["old_pairing_total_prague"] / r["old_pairing_total_cancun"] - 1) for r in pairing]
    need("%.1f %.1f" % (min(adds), max(adds)) == "2.6 9.4", "old E5 statement does not come back")
    need(all(r["tx_cancun"] == r["tx_prague"] == r["tx_7976"] for r in pairing), "pairing narrative")
    para("Old statement: \"the Prague floor added 2.6 to 9.4 percent\" to the pairing route (it comes back from the old table: %.1f to %.1f)."
         % (min(adds), max(adds)),
         "**Correct statement: the floor adds nothing to the pairing route, under Prague or under EIP-7976.** At every measured size, 1 to 512",
         "public inputs, the execution gas is %.1f to %.1f times the standard calldata charge, so `calldata_std + exec` exceeds both floors"
         % (S["E5 pairing route (12 rows, exec measured)"]["ratio"][0], S["E5 pairing route (12 rows, exec measured)"]["ratio"][2]),
         "(by %s to %s gas under Prague and %s to %s under EIP-7976) and the transaction costs `21000 + calldata_std + exec` under all three rules:"
         % (n(-max(r["slack_7623"] for r in pairing)), n(-min(r["slack_7623"] for r in pairing)), n(-max(r["slack_7976"] for r in pairing)), n(-min(r["slack_7976"] for r in pairing))),
         "%s gas at 1 public input, %s at 512. The floors raise the hash route only; the pairing route is untouched."
         % (n(pairing[0]["tx_cancun"]), n(pairing[-1]["tx_cancun"])))
    add("**Break-even.** Method of the old table, kept and first checked against it (all 18 old rows come back): the hash route is STIR,")
    add("the cheapest protocol; the crossing is where the piecewise-linear pairing curve through the 12 measured sizes reaches the")
    add("hash route's gas, rounded to a whole public input; it is reported only inside the measured range, 1 to 512.")
    add("")
    rows = []
    for cfg in sorted({b["config"] for b in be}):
        cells = [cfg]
        for rule in RULES:
            b = [x for x in be if x["config"] == cfg and x["rule"] == rule][0]
            if rule != "7976":
                need(b["old_breakeven_public_inputs"] or int(b["old_hash_route_gas"]) > pairing[-1]["old_pairing_total_" + rule], "old row outside the range on the low side")
                cells += [n(b["old_hash_route_gas"]), b["old_breakeven_public_inputs"] or "above 512"]
            cells += [n(b["hash_route_tx"]), b["breakeven_public_inputs"] or ("above 512" if b["side"] == "above" else "below 1")]
        rows.append(cells)
    R.extend(table(["config", "old cancun hash route", "old crossing", "new tx_cancun", "new crossing",
                    "old prague hash route", "old crossing", "new tx_prague", "new crossing",
                    "new tx_7976 (no old row)", "new crossing"], rows))
    add("")
    cnt = {rule: [b for b in be if b["rule"] == rule and b["inside_measured_range"] == "yes"] for rule in RULES}
    oldcnt = {f: [r for (c, ff), r in be_old.items() if ff == f and r["inside_measured_range"] == "yes"] for f in ("cancun", "prague")}
    need(len(oldcnt["cancun"]) + len(oldcnt["prague"]) == 11, "old E5 count")
    oldx = [int(r["breakeven_public_inputs"]) for f in oldcnt for r in oldcnt[f]]
    need((min(oldx), max(oldx)) == (218, 469), "old E5 range")
    need(all(b["hash_route_is_gas_winner"] for b in be), "STIR is not the cheapest hash route somewhere")

    def rng(bs):
        xs = [int(b["breakeven_public_inputs"]) for b in bs]
        if not xs:
            return "none"
        return "%d" % xs[0] if min(xs) == max(xs) else "%d to %d" % (min(xs), max(xs))
    cancun_same = all(b["breakeven_public_inputs"] == b["old_breakeven_public_inputs"] for b in be if b["rule"] == "cancun")
    para("Old result: the crossing lies inside the measured range in 11 of 18 configuration and fork combinations (Cancun %d of 9, Prague %d of 9),"
         % (len(oldcnt["cancun"]), len(oldcnt["prague"])),
         "at 218 to 469 public inputs. Correct:",
         "",
         "- **Cancun: %d of 9 inside, at %s public inputs%s.** Both routes gain the same 21000, so nothing moves."
         % (len(cnt["cancun"]), rng(cnt["cancun"]), "; every crossing is identical to the old one" if cancun_same else ""),
         "- **Prague: %d of 9 inside, at %s public inputs** (old: %d of 9, at %s). The old table charged the floor on top of execution"
         % (len(cnt["prague"]), rng(cnt["prague"]), len(oldcnt["prague"]), rng(oldcnt["prague"])),
         "  on both routes; correctly the hash route pays the floor *instead of* its execution and the pairing route pays no floor at all.",
         "- **EIP-7976: %d of 9 inside, at %s public inputs** (the old table had no row for this rule). In the other %d configurations the"
         % (len(cnt["7976"]), rng(cnt["7976"]), 9 - len(cnt["7976"])),
         "  hash route costs more than the pairing route at 512 public inputs (%s), the largest size measured." % n(pairing[-1]["tx_7976"]),
         "",
         "Over the three rules the crossing is inside the measured range in %d of 27 combinations; over Cancun and Prague, the two the old table"
         % sum(len(v) for v in cnt.values()),
         "covered, in %d of 18 (old: 11 of 18)." % (len(cnt["cancun"]) + len(cnt["prague"])))

    # =============================================================================================
    # (f) what flips
    # =============================================================================================
    add("## 6. Qualitative claims that flip or change materially")
    add("")
    flips = [
        "**Cap, MODEL.** \"FRI exceeds the cap in two configurations under the scheduled floor\" -> **one** (d22_rate1, by %s gas, %.2f percent). d20_rate1 fits at %.1f percent of the cap."
        % (n(d22["tx_7976"] - CAP), 100 * (d22["tx_7976"] - CAP) / CAP, 100 * d20["tx_7976"] / CAP),
        "**Cap, E9.** \"Both over-cap FRI configurations exceed the cap at every bit count measured\" -> false. d20_r1 is never over; d22_r1 is over at 0 to 20 bits and under at %d bits."
        % first_under,
        "**Cap, E11.** \"No folding factor and no grinding setting reaches the cap on its own, so the rate is the parameter that decides feasibility\" -> false under EIP-7976: %d of %d rate-1/2 FRI points at 2^22 are under the cap, and the 2^20 default was never over. Points over the cap: %d of 336, not %d."
        % (reach[("fri", 22, "7976")][1], reach[("fri", 22, "7976")][2], tot[4], tot[0]),
        "**Rate lever, E11.** \"The rate takes both over-cap FRI configurations under the cap (17,933,298 -> 10,804,221; 21,877,157 -> 12,965,367)\" -> only the 2^22 one was over (%s -> %s); the 2^20 one goes %s -> %s, under the cap at both ends. The rate is still the largest single lever on gas (section 4.3)."
        % (n(a22["tx_7976"]), n(b22["tx_7976"]), n(a20["tx_7976"]), n(b20["tx_7976"])),
        "**What the gas of a hash-based verification is made of.** Under both floors it is a pure calldata count at every measured point: `21000 + 64 x bytes` under EIP-7976 and `21000 + 40 x nonzero + 10 x zero` under Prague. Verifier hashes and folding arithmetic are free inside the slack (median slack under EIP-7976: %s gas in E9, %s in E11). At these sizes, any sentence that attributes a share of the gas under a floor to hashing or to execution is wrong; the four-term law prices the Cancun rule only."
        % (n(S["E9 (132 points)"]["s76"][1]), n(S["E11 (336 points)"]["s76"][1])),
        "**Objective gap, E11.** \"The folding factor that minimises hashes is not the one that minimises gas in 17 / 18 pairs, at up to 1.43x (FRI) and 2.11x (STIR)\" -> %d / 18, at up to %.2fx (FRI) and %.2fx (STIR) under EIP-7976. The direction holds; the magnitudes change."
        % (s7["fri"][0] + s7["stir"][0], s7["fri"][1], s7["stir"][1]),
        "**Bytes as a proxy, E11.** \"Argument size is a better proxy and still wrong in 2 of 18\" -> under EIP-7976 it is not a proxy but the objective itself: wrong in 0 of 18, by construction. Under Prague %d of 18; under Cancun %d of 18."
        % (sp["fri"][2] + sp["stir"][2], sc["fri"][2] + sc["stir"][2]),
        "**Grinding, E9 (changes little).** \"13.9 to 16.8 percent by 20 bits\" -> %.1f to %.1f percent under EIP-7976 (%.1f to %.1f under Prague, %.1f to %.1f under Cancun). Monotonicity holds (0 of %d steps rise)."
        % (min(c7["cut"]), max(c7["cut"]), min(cp["cut"]), max(cp["cut"]), min(cc["cut"]), max(cc["cut"]), steps),
        "**Pareto, E11.** \"251 of 336 dominated\" -> %d under EIP-7976 (%d Prague, %d Cancun); default dominated in %d of 6 groups, was 2."
        % (par["7976"][0], par["prague"][0], par["cancun"][0], par["7976"][2]),
        "**Best tuned point.** 1,829,847 under Cancun / 4,688,018 under the floor -> %s under Cancun, %s under Prague, %s under EIP-7976. The floor optimum is %s (%s d%d_rate%d folding %d g=%d, the fewest bytes of the surface); its price falls by %.1f percent. The cost of the floor to the best point is %.2fx, not %.2fx."
        % (n(best["cancun"]["tx_cancun"]), n(best["prague"]["tx_prague"]), n(best["7976"]["tx_7976"]),
           "the same point as before" if best["7976"] is best["old"] else "a different point",
           best["7976"]["proto"], best["7976"]["_"]["deg"], best["7976"]["_"]["rate"], best["7976"]["_"]["folding"], best["7976"]["_"]["g"],
           pct(best["7976"]["tx_7976"], best["old"]["_"]["old_glam"] + BASE), best["7976"]["tx_7976"] / best["cancun"]["tx_cancun"], 4688018 / 1829847),
        "**Tuning.** Default over best inside one protocol and degree: %.2f to %.2fx under EIP-7976 against %.2f to %.2fx in the old column, so what tuning buys is almost unchanged as a ratio, while every floor figure of the surface falls by %.1f to %.1f percent (new against old + 21000)."
        % (min(x[0] for x in buy["7976"]), max(x[0] for x in buy["7976"]), min(x[0] for x in buy["old"]), max(x[0] for x in buy["old"]),
           min(pct(r["tx_7976"], r["_"]["old_glam"] + BASE) for r in e11), max(pct(r["tx_7976"], r["_"]["old_glam"] + BASE) for r in e11)),
        "**E5, pairing route.** \"The Prague floor added 2.6 to 9.4 percent\" -> it adds 0: no floor binds on the pairing route at any measured size, under Prague or EIP-7976.",
        "**E5, break-even.** Inside the measured range in 11 of 18 (Cancun %d, Prague %d) -> Cancun %d, Prague %d, and EIP-7976 %d of 9. Under Prague the crossings were at %s public inputs and are at %s."
        % (len(oldcnt["cancun"]), len(oldcnt["prague"]), len(cnt["cancun"]), len(cnt["prague"]), len(cnt["7976"]),
           rng(oldcnt["prague"]), rng(cnt["prague"])),
        "**Prague column of E9 and E11.** The stored `gas_prague` equals `gas_cancun` on all %d + %d rows (the collectors' price table gives Prague the Cancun prices, so no floor was applied at all). Correctly the Prague floor binds on every one of them and the transaction costs %.1f to %.1f percent more than that column plus 21000."
        % (e9_quirk, e11_quirk,
           min(100 * (r["tx_prague"] / (r["_"]["old_prague"] + BASE) - 1) for r in e9 + e11), max(100 * (r["tx_prague"] / (r["_"]["old_prague"] + BASE) - 1) for r in e9 + e11)),
        "**PLAN.md, SQ1 (planning text; no script in the repository produces its figures).** \"Bytes posted dominate: 75 to 78 percent of the gas under Cancun and 88 to 90 percent under the Prague floor\". A share below 100 percent under a floor presupposes the additive price. With the floor binding, calldata is 100 percent of the gas above the 21000 under Prague and EIP-7976; under Cancun, in `MODEL_V2.csv`, `calldata_std` is %.1f to %.1f percent of `calldata_std + exec` for STIR and FRI."
        % (min(100 * r["calldata_std"] / (r["calldata_std"] + r["exec"]) for r in sf), max(100 * r["calldata_std"] / (r["calldata_std"] + r["exec"]) for r in sf)),
        "**Unchanged.** STIR is the cheapest protocol in all 9 configurations under every rule and the order of the three protocols is the same in all 27 combinations; gas order and verifier-time order of STIR and FRI disagree in 9 of 9; gas never rises with a grinding bit; the hash-optimal folding factor is still not the gas-optimal one; the rate is still the largest lever; every Cancun figure (plus 21000); every measured counter and proving time.",
    ]
    for i, f in enumerate(flips, 1):
        add("%d. %s" % (i, f))
    add("")

    # =============================================================================================
    # sanity checks
    # =============================================================================================
    add("## 7. Sanity checks")
    add("")
    add("### 7.1 Four rows recomputed by hand")
    add("")
    add("Written out from the counters with plain arithmetic, then compared by the script with the row it wrote to the V2 table")
    add("(the script stops if they differ).")
    add("")

    def hand(title, r, b, z, old_c, old_note):
        nz = b - z
        std = 16 * nz + 4 * z
        ex = old_c - std
        f23 = 40 * nz + 10 * z
        f76 = 64 * b
        txc = 21000 + std + ex
        txp = 21000 + (f23 if f23 > std + ex else std + ex)
        tx7 = 21000 + (f76 if f76 > std + ex else std + ex)
        need((nz, std, ex, f23, f76, txc, txp, tx7) ==
             (r["nonzero"], r["calldata_std"], r["exec"], r["floor_7623"], r["floor_7976"], r["tx_cancun"], r["tx_prague"], r["tx_7976"]),
             "hand check differs from the table: " + title)
        add("**%s**" % title)
        add("")
        add("- bytes = %s, zero = %s, so nonzero = %s - %s = %s" % (n(b), n(z), n(b), n(z), n(nz)))
        add("- calldata_std = 16 x %s + 4 x %s = %s + %s = %s" % (n(nz), n(z), n(16 * nz), n(4 * z), n(std)))
        add("- exec = old Cancun figure - calldata_std = %s - %s = %s (%s)" % (n(old_c), n(std), n(ex), old_note))
        add("- floor_7623 = 40 x %s + 10 x %s = %s + %s = %s" % (n(nz), n(z), n(40 * nz), n(10 * z), n(f23)))
        add("- floor_7976 = 64 x %s = %s" % (n(b), n(f76)))
        add("- tx_cancun = 21000 + %s + %s = %s" % (n(std), n(ex), n(txc)))
        add("- tx_prague = 21000 + max(%s, %s) = 21000 + %s = %s (floor %s)" % (n(std + ex), n(f23), n(max(std + ex, f23)), n(txp), "binds" if f23 > std + ex else "does not bind"))
        add("- tx_7976 = 21000 + max(%s, %s) = 21000 + %s = %s (floor %s; slack = %s - %s = %s)" % (
            n(std + ex), n(f76), n(max(std + ex, f76)), n(tx7), "binds" if f76 > std + ex else "does not bind", n(f76), n(std + ex), n(f76 - std - ex)))
        add("- against the cap 16,777,216: tx_7976 is %s" % ("over by %s" % n(tx7 - CAP) if tx7 > CAP else "under by %s" % n(CAP - tx7)))
        return std, ex, f23, f76

    std, ex, f23, f76 = hand("MODEL, d22_rate1, FRI (the pair at the cap)", d22, d22["bytes"], d22["zero"], d22["old_gas_cancun"],
                             "the law gives %s x %s + %s x %s + %s / 32 x %s = %.2f" % (n(d22["vhash"]), P_HASH, n(d22["folded"]), P_FOLD, n(d22["bytes"]), P_WORD, law(d22["vhash"], d22["folded"], d22["bytes"])))
    add("- old additive figures: prague %s + %s = %s, glamsterdam %s + %s = %s; both are what `MODEL.csv` stores" % (
        n(f23), n(ex), n(f23 + ex), n(f76), n(ex), n(f76 + ex)))
    need(f23 + ex == d22["old_gas_prague"] and f76 + ex == d22["old_gas_glamsterdam"], "hand check, old additive figures")
    add("")
    r9 = [r for r in e9 if r["bench"] == "d18_rate3_g24" and r["proto"] == "stir"][0]
    std, ex, f23, f76 = hand("E9, d18_rate3, STIR, 24 bits (the old \"best point under the floor\", 4,688,018)", r9, r9["_"]["bytes"], r9["_"]["zero"], r9["_"]["old_cancun"],
                             "the law gives %.2f" % law(r9["_"]["vhash"], int(r9["folded"]), r9["_"]["bytes"]))
    add("- old additive glamsterdam: %s + %s = %s, the stored `gas_glamsterdam`" % (n(f76), n(ex), n(f76 + ex)))
    need(f76 + ex == r9["_"]["old_glam"] == 4688018, "hand check E9")
    add("")
    r11 = max(e11, key=lambda r: r["exec"] / r["calldata_std"])
    std, ex, f23, f76 = hand("E11, %s (%s): the point of the surface closest to leaving the Prague floor, exec / calldata_std = %s" % (r11["bench"], r11["proto"], r11["exec_over_calldata_std"]),
                             r11, r11["_"]["bytes"], r11["_"]["zero"], r11["_"]["old_cancun"], "the law gives %.2f" % law(r11["_"]["vhash"], int(r11["folded"]), r11["_"]["bytes"]))
    add("- old additive glamsterdam: %s + %s = %s, the stored `gas_glamsterdam`" % (n(f76), n(ex), n(f76 + ex)))
    need(f76 + ex == r11["_"]["old_glam"], "hand check E11")
    add("")
    r5 = pairing[-1]
    hand("E5, pairing route, 512 public inputs (a row where no floor binds)", r5, r5["calldata_bytes"], r5["zero"], r5["old_pairing_total_cancun"],
         "equal to the measured `exec_gas` of the old table")
    add("- old prague total: %s + %s = %s, the stored `pairing_total_prague`; correct tx_prague is %s" % (
        n(r5["floor_7623"]), n(r5["exec"]), n(r5["floor_7623"] + r5["exec"]), n(r5["tx_prague"])))
    need(r5["floor_7623"] + r5["exec"] == r5["old_pairing_total_prague"], "hand check E5")
    add("")

    add("### 7.2 Invariants checked on every row")
    add("")
    add("Rows checked: %d (MODEL 27, E9 132, E11 336, E4 20, E5 pairing 12). The script stops on the first failure; it did not stop." % checked)
    add("")
    add("- `tx_prague >= tx_cancun` on every row: holds.")
    add("- `tx_7976 >= tx_prague` on every row: holds.")
    add("- `tx_cancun = old Cancun figure + 21000` on every row: holds.")
    add("- new <= additive + 21000, i.e. `tx_prague <= floor_7623 + exec + 21000` and `tx_7976 <= floor_7976 + exec + 21000`, on every row: holds.")
    add("- new <= **stored** old + 21000: holds for all 81 figures of `MODEL.csv`, for `gas_cancun` and `gas_glamsterdam` of all 132 + 336 rows")
    add("  of E9 and E11, and **fails for the stored `gas_prague` of E9 (%d of 132 rows) and E11 (%d of 336 rows)**. That failure is expected"
        % (stored_prague_low["E9"], stored_prague_low["E11"]))
    add("  and is a finding, not a bug of this script: in those two files `gas_prague` is a copy of `gas_cancun` (`SCHED[\"prague\"] = (16, 4)` in")
    add("  `e9_collect.py` and `e11_collect.py`), so the stored Prague figure had no floor in it and was too low, not too high.")
    add("- Every stored figure that this script takes apart is first recomputed with the old formula and must come back exactly: the 81")
    add("  figures of `MODEL.csv`, `gas_glamsterdam` and `over_cap` of every E9 and E11 row, the 18 rows of the E5 break-even table, and the")
    add("  old headlines quoted above (13.9 to 16.8; 0 of 114; 17 / 18, 1.43x, 2.11x, 2 / 18; 251 of 336; 1,829,847; 4,688,018; 2.6 to 9.4; 11 of 18; 218 to 469).")
    add("- `exec` (old Cancun figure minus `calldata_std`) agrees with the four-term law on the stored counters to within the 0.5 gas of the")
    add("  old rounding on every MODEL, E9 and E11 row.")
    between = {rule: 0 for rule in RULES}
    same20 = []
    for m in sf:
        d = curves[(m["deg"], m["rate"], m["proto"])]
        for rule in RULES:
            between[rule] += d[24]["tx_" + rule] < m["tx_" + rule] <= d[20]["tx_" + rule]
        if all(m[c] == d[20]["_"][c] for c in ("bytes", "zero", "vhash")):
            same20.append(m)
    need(all(m["rate"] == 3 for m in same20), "MODEL pairs that coincide with the 20-bit point")
    add("- Cross-check between tables: `MODEL.csv` was measured at 22 bits of grinding, so each of its 18 STIR and FRI figures should lie")
    add("  between the E9 points of the same configuration at 24 bits (exclusive) and at 20 bits (inclusive). It does in %d, %d and %d of 18"
        % (between["cancun"], between["prague"], between["7976"]))
    add("  pairs under Cancun, Prague and EIP-7976; %d of the 18, all at rate 1/8, carry the same bytes, zero bytes and verifier hashes as"
        % len(same20))
    add("  their 20-bit point. The 72 points E9 and E11 share (fk = 8) carry identical counters and prices in both files.")
    shared = 0
    k9 = {(r["deg"], r["rate"], r["g"], r["proto"]): r for r in e9}
    for r in e11:
        k = (r["deg"], r["rate"], r["g"], r["proto"])
        if r["fk"] == "8" and k in k9:
            need(all(k9[k][c] == r[c] for c in ("bytes", "zero", "vhash", "folded", "tx_cancun", "tx_prague", "tx_7976")), "E9 and E11 disagree at %s" % (k,))
            shared += 1
    need(shared == 72 and all(v == 18 for v in between.values()), "cross-checks between tables")
    add("")

    # =============================================================================================
    add("## 8. What the code does that the task description did not say")
    add("")
    notes = [
        "`e9_collect.py` and `e11_collect.py` do not price Prague additively: their table is `SCHED = {\"cancun\": (16, 4), \"prague\": (16, 4), \"glamsterdam\": (64, 64)}`, so `gas_prague` in `E9_CURVE.csv` and `E11_SURFACE.csv` is identical to `gas_cancun` on every row. Only `gas_glamsterdam` there is additive (64 x bytes + execution). The additive Prague price (40/10 + execution) is in `model.py`, `e9_curve.py` and `e5_breakeven.mjs`.",
        "`E9_CURVE.csv` was written by `e9_collect.py` (its header matches), not by `e9_curve.py`. `e9_curve.py` prices the fourth term on `ceil(bytes / 32)` words; the two collectors and `model.py` price it on `bytes / 32` exactly, and `words_ceil` in the CSVs \"prices nothing\" (the collectors' own note). The cost law in the description holds with bytes / 32, not with `words_ceil`.",
        "The 21000 is in none of the stored gas figures read here (MODEL, E9, E11, E5, and `gas_measured` of E4). Among the files named in the task it appears only in `units.mjs` and `pilot/run2.mjs`, inside `intrinsicCancun` / `intrinsicPrague`; in `units.mjs` it cancels in the least-squares slope.",
        "`units.mjs` and `pilot/run2.mjs` implement \"EIP-7623\" as `max(21000 + 4 x tokens, 21000 + 10 x tokens)`: execution is missing from the first argument, so that maximum is always the floor. Their output `prague_gas_per_nonzero_byte` (about 39.85 in E3) is therefore the floor price per byte, and `model.py` uses it only as a cross-check of the constant 40. `specs/e3_evm_units.toml` only names those metrics.",
        "`harness/bench.py` and `jobs/common.sh` contain no pricing: the grep matches `sched_setaffinity` / `sched_getaffinity`.",
        "`e10_multiproof.mjs` defines `PRICE = { cancun: [16, 4], glamsterdam: [64, 64] }` and never uses it; it prints raw execution gas and calldata byte counts, and no E10 result file with priced gas exists in the repository. Nothing to recompute.",
        "`MODEL.csv` has three protocol columns, not two: STIR, FRI and WHIR, so 27 (configuration, protocol) pairs. The \"18 MODEL pairs\" are STIR and FRI; WHIR's 9 are reported separately as estimates.",
        "No script in the repository writes `20261218-e5-breakeven.csv`; `e5_breakeven.mjs` prints the pairing table only, with Cancun and Prague columns and no EIP-7976 column. The break-even method was recovered from the numbers (linear interpolation between measured sizes, rounded to a whole public input, hash route = `stir_gas` of `MODEL.csv`) and reproduces all 18 old rows.",
        "`e11_report.py` takes the reference default at g = 20 although its constant says `DEF_G = 22`; the grid has no 22-bit point. The same convention is kept here.",
        "`20261218-e4-shapes.csv` has 13 names in its header and 15 fields in every row (the header on disk lacks the `leaves` and `words` names that `fri_model_check.mjs` prints today). It is read by position here, with three identities checked on every row. E4 was not in the task; it is included because it is the only place where the execution gas of a hash-based verification was measured rather than modelled.",
        "`results/workstation/MODEL_pilot.csv` (an earlier table with STIR and FRI under `cancun` and `prague`) and `results/workstation/E3/20261216-203028_units.csv` (the `prague_*` unit prices of note 4) also match the grep. Neither was re-priced: the columns of the first are not the ones `model.py` writes today, so its figures could not be recomputed and taken apart the way the other tables were, and `MODEL.csv` covers the same nine configurations; the second holds unit prices, not transaction gas.",
        "EIP-7976's page gave status Last Call with a deadline of 2026-11-01 when read; the deadline has passed and the page still said Last Call. EIP-7623's page gave Final.",
    ]
    for i, f in enumerate(notes, 1):
        add("%d. %s" % (i, f))
    add("")

    add("## 9. Files")
    add("")
    add("Written by `harness/floor_fix.py` (new files; no old file was changed):")
    add("")
    rowsn = {"model": len(model), "e9": len(e9), "e11": len(e11), "e4": len(e4), "e5_pairing": len(pairing), "e5_breakeven": len(be)}
    for k in ("model", "e9", "e11", "e5_pairing", "e5_breakeven", "e4"):
        add("- `%s` (%d rows) beside `%s`" % (OUT[k], rowsn[k], IN[k]))
    add("- `%s` (this file)" % OUT["report"])
    add("")
    add("Columns added to every V2 table of gas figures (all but the break-even table, which has its own columns): `nonzero`, `calldata_std`, `exec`, `exec_over_calldata_std`, `floor_7623`, `floor_7976`, `tx_cancun`,")
    add("`tx_prague`, `tx_7976`, `floor_binds_prague`, `floor_binds_7976`, `over_cap_cancun`, `over_cap_prague`, `over_cap_7976`, `slack_7623`,")
    add("`slack_7976` (floor minus `calldata_std + exec`; negative when the floor does not bind), `counters_source`, `exec_source`. Flags are 0 or 1.")
    add("The old gas columns are kept under the prefix `old_` so that no V2 column can be mistaken for an old one. `MODEL_V2.csv` is one row a")
    add("(configuration, protocol) pair instead of one row a (configuration, fork).")
    add("")
    add("Inputs (first 12 hex digits of SHA-256):")
    add("")
    for k in ("model", "e1", "e2", "shapes", "e4", "e5_pairing", "e5_breakeven", "e9", "e11"):
        add("- `%s` %s" % (IN[k], sha(IN[k])))
    add("")

    P = S["E5 pairing route (12 rows, exec measured)"]
    over_p = (min(100 * ((r["old_gas_prague"] + BASE) / r["tx_prague"] - 1) for r in model), max(100 * ((r["old_gas_prague"] + BASE) / r["tx_prague"] - 1) for r in model))
    over_7 = mmm([100 * ((int(r["old_gas_glamsterdam"]) + BASE) / r["tx_7976"] - 1) for r in model + e9 + e11])
    over_7 = (over_7[0], over_7[2])
    summ = [
        "## Summary",
        "",
        "With the floor priced as an alternative, **the floor binds in every hash-based verification in the repository, so the transaction",
        "pays 21000 plus the floor and nothing for its execution**: `21000 + 64 x bytes` under EIP-7976 and `21000 + 40 x nonzero + 10 x zero`",
        "under Prague. That holds for all 18 STIR and FRI pairs of MODEL (and the 9 WHIR estimates), all 132 E9 points, all 336 E11 points, and",
        "the 20 shapes of E4 whose execution was measured. Under EIP-7976 the verdict has a margin of at least %.2fx on the modelled execution;"
        % min(S[k]["m76"][0] for k in S if not k.startswith("E5")),
        "under Prague it is thin, inside the cost law's worst error, for %d E11 points and %d WHIR estimates (section 2)." % (len(thin["E11"]), len(thin["WHIR"])),
        "The old EIP-7976 figures were too high by %.1f to %.1f percent over MODEL, E9 and E11; `MODEL.csv`'s Prague figures were too high by" % over_7,
        "%.1f to %.1f percent; the Prague column of E9 and E11 held no floor at all and was too low. The pairing route of E5 pays no floor" % over_p,
        "under either rule. One FRI configuration, not two, exceeds the EIP-7825 cap, by %.2f percent, and 24 bits of grinding bring it under." % (100 * (d22["tx_7976"] - CAP) / CAP),
        "",
    ]
    rows = [
        ["MODEL: pairs over the cap under the scheduled floor", "FRI d20_rate1 and d22_rate1", "FRI d22_rate1 only (%s, over by %s)" % (n(d22["tx_7976"]), n(d22["tx_7976"] - CAP))],
        ["MODEL: cheapest protocol", "STIR in 9 / 9, every fork", "STIR in 9 / 9, every rule"],
        ["Floor binds, Prague", "not computed", "18 / 18 MODEL (STIR, FRI), 132 / 132 E9, 336 / 336 E11; 0 / 12 pairing route"],
        ["Floor binds, EIP-7976", "not computed", "18 / 18 MODEL (STIR, FRI), 132 / 132 E9, 336 / 336 E11; 0 / 12 pairing route"],
        ["E9: saving by 20 bits of grinding", "13.9 to 16.8 %", "%.1f to %.1f %% (EIP-7976), %.1f to %.1f %% (Prague), %.1f to %.1f %% (Cancun)"
         % (min(c7["cut"]), max(c7["cut"]), min(cp["cut"]), max(cp["cut"]), min(cc["cut"]), max(cc["cut"]))],
        ["E9: steps where gas rises", "0 of 114", "0 of %d under each rule" % steps],
        ["E9: FRI over the cap along the grinding axis", "d20_r1 and d22_r1, at every level", "d22_r1 only, at 0 to 20 bits; under at %d bits" % first_under],
        ["E11: hash-optimal != gas-optimal (g = 20)", "17 / 18; up to 1.43x FRI, 2.11x STIR",
         "%d / 18; %.2fx, %.2fx (EIP-7976). %d / 18; %.2fx, %.2fx (Prague). %d / 18; %.2fx, %.2fx (Cancun)"
         % (s7["fri"][0] + s7["stir"][0], s7["fri"][1], s7["stir"][1], sp["fri"][0] + sp["stir"][0], sp["fri"][1], sp["stir"][1],
            sc["fri"][0] + sc["stir"][0], sc["fri"][1], sc["stir"][1])],
        ["E11: byte-optimal != gas-optimal", "2 / 18", "%d / 18 (EIP-7976), %d / 18 (Prague), %d / 18 (Cancun)"
         % (s7["fri"][2] + s7["stir"][2], sp["fri"][2] + sp["stir"][2], sc["fri"][2] + sc["stir"][2])],
        ["E11: points over the cap", "%d of 336" % tot[0], "%d (EIP-7976), %d (Prague), %d (Cancun)" % (tot[4], tot[3], tot[2])],
        ["E11: rate 1/2 -> 1/4, FRI 2^20", "17,933,298 -> 10,804,221", "%s -> %s (EIP-7976)" % (n(a20["tx_7976"]), n(b20["tx_7976"]))],
        ["E11: rate 1/2 -> 1/4, FRI 2^22", "21,877,157 -> 12,965,367", "%s -> %s (EIP-7976)" % (n(a22["tx_7976"]), n(b22["tx_7976"]))],
        ["E11: dominated points (proving time against gas, inside each degree and protocol)", "251 of 336",
         "%d (EIP-7976), %d (Prague), %d (Cancun)" % (par["7976"][0], par["prague"][0], par["cancun"][0])],
        ["E11: best tuned point", "1,829,847 Cancun; 4,688,018 floor",
         "%s Cancun; %s Prague; %s EIP-7976" % (n(best["cancun"]["tx_cancun"]), n(best["prague"]["tx_prague"]), n(best["7976"]["tx_7976"]))],
        ["E11: tuning buys (default / best, per protocol and degree)", "%.2f to %.2fx" % (min(x[0] for x in buy["old"]), max(x[0] for x in buy["old"])),
         "%.2f to %.2fx (EIP-7976)" % (min(x[0] for x in buy["7976"]), max(x[0] for x in buy["7976"]))],
        ["E5: what the Prague floor adds to the pairing route", "2.6 to 9.4 %", "0 (no floor binds; exec is %.1f to %.1f x calldata)" % (P["ratio"][0], P["ratio"][2])],
        ["E5: crossing inside the measured range", "11 of 18 (Cancun 7, Prague 4), at 218 to 469 public inputs",
         "Cancun %d of 9 (%s), Prague %d of 9 (%s), EIP-7976 %d of 9 (%s)"
         % (len(cnt["cancun"]), rng(cnt["cancun"]), len(cnt["prague"]), rng(cnt["prague"]), len(cnt["7976"]), rng(cnt["7976"]))],
    ]
    summ += table(["headline", "old", "new"], rows, ["---", "---", "---"])
    summ += ["", "Old figures exclude the 21000 of a transaction; new ones include it.", ""]
    R[summary_at:summary_at] = summ

    # ---- nothing is written until every check above has passed -------------------------------------
    write_csv("model", MODEL_COLS, model)
    write_csv("e9", e9_cols, [{k: v for k, v in r.items() if k != "_"} for r in e9])
    write_csv("e11", e11_cols, [{k: v for k, v in r.items() if k != "_"} for r in e11])
    write_csv("e4", E4_COLS, e4)
    write_csv("e5_pairing", PAIRING_COLS, pairing)
    write_csv("e5_breakeven", BREAKEVEN_COLS, be)
    text = "\n".join(R).rstrip("\n") + "\n"
    (ROOT / OUT["report"]).write_text(text)
    print("floor_fix: %d rows checked; wrote" % checked, file=sys.stderr)
    for k in OUT:
        print("  " + OUT[k], file=sys.stderr)


if __name__ == "__main__":
    main()
