#!/usr/bin/env python3
"""E12: tables for REPORT.md, computed from the CSVs of one run directory (results/<machine>/E12).

  python3 harness/veto2/e12_summary.py results/<machine>/E12 > results/<machine>/E12/tables.md
"""
import csv
import statistics as st
import sys
from pathlib import Path

d = Path(sys.argv[1])
rows = lambda name: list(csv.DictReader(open(d / name))) if (d / name).exists() else None  # noqa: E731
out = []
p = out.append

p("## E12d: parameters and sizes\n")
p("| set | n0 | rho | kappa | M | D | t | g | m | h | body B | tree B | conv. proof B | prove ms | grind tries | build ms | commit ms | runtime B | deploy exec |")
p("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for s in ("S", "Mid", "L"):
    m = rows(f"e12d_{s}_meta.csv")
    if not m:
        continue
    r = m[0]
    p("| " + " | ".join(r[k] for k in ("set", "n0", "rho", "kappa", "M", "D", "t", "g", "m", "h", "body_bytes", "tree_bytes",
                                         "proof_bytes", "prove_ms", "grind_tries", "build_ms", "commit_ms", "runtime_bytes",
                                         "deploy_exec")) + " |")

p("\n## E12d: gas (exec = executionGasUsed; calldata bytes zero/non-zero; transaction gas under three rules)\n")
p("For gate rows with several instances (several q), the value is the median and [min-max] over the instances.\n")
p("| set | tx | gate | r | n | exec | bytes (zero/nonzero) | tx_cancun | tx_prague | tx_7976 |")
p("|---|---|---|---|---|---|---|---|---|---|")
for s in ("S", "Mid", "L"):
    g = rows(f"e12d_{s}.csv")
    if not g:
        continue
    groups = {}
    for r in g:
        groups.setdefault((r["tx"], r["gate"], r["r"]), []).append(r)
    for (tx, gate, rr), rs in groups.items():
        def f(k):
            v = [int(x[k]) for x in rs]
            return f"{int(st.median(v))}" if min(v) == max(v) else f"{int(st.median(v))} [{min(v)}-{max(v)}]"
        ok = all(x["ok"] == "1" for x in rs)
        p(f"| {s} | {tx} | {gate} | {rr} | {len(rs)}{'' if ok else ' (NOT ALL OK)'} | {f('exec')} | {f('bytes')} ({f('zero')}/{f('nonzero')}) | {f('tx_cancun')} | {f('tx_prague')} | {f('tx_7976')} |")

p("\n## E12b: outcome by class and cell hit\n")
p("| set | class:cell | n | gate false | verifyRef rejects | gate false, verifyRef accepts | both | neither |")
p("|---|---|---|---|---|---|---|---|")
for s in ("S", "Mid", "L"):
    b = rows(f"e12b_{s}_by_cell.csv")
    if not b:
        continue
    for r in b:
        p(f"| {s} | {r['class_cell']} | {r['n']} | {r['gate_false']} | {r['ref_reject']} | {r['gate_false_ref_accepts']} | {r['both']} | {r['neither']} |")

p("\n## E12b: first false gate kind, mutations only (alg excluded)\n")
p("| set | first false gate kind | n |")
p("|---|---|---|")
for s in ("S", "Mid", "L"):
    b = rows(f"e12b_{s}.csv")
    if not b:
        continue
    cnt = {}
    for r in b:
        if r["class"] == "alg":
            continue
        k = r["first_false"].split("(")[0] or "(none)"
        cnt[k] = cnt.get(k, 0) + 1
    for k, v in sorted(cnt.items()):
        p(f"| {s} | {k} | {v} |")

p("\n## E12c: outcomes by gate kind and attack (all must be reverts)\n")
p("| set | kind | attack | outcomes |")
p("|---|---|---|---|")
for s in ("S", "Mid"):
    c = rows(f"e12c_{s}_summary.csv")
    if not c:
        continue
    for r in c:
        p(f"| {s} | {r['kind']} | {r['attack']} | {r['outcomes']} |")

p("\n## E12a: outcomes\n")
p("| set | objections | outcomes |")
p("|---|---|---|")
for s in ("S", "Mid", "L"):
    a = rows(f"e12a_{s}.csv")
    if not a:
        continue
    cnt = {}
    for r in a:
        cnt[r["evm"]] = cnt.get(r["evm"], 0) + 1
    p(f"| {s} | {len(a)} | {' '.join(f'{k}:{v}' for k, v in cnt.items())} |")
print("\n".join(out))
