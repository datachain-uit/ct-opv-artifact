#!/usr/bin/env python3
"""Join the workload vectors of E1 with the unit prices of E3 into the on-chain cost of one verification.

    gas = bytes * price_per_byte + hash_calls * price_per_hash

Both factors are measured, never assumed: the bytes and the hash calls come from the reference
implementations (E1), the prices from the pinned EVM (E3). The CPU time of the verifier is carried along
untouched, because the question of the paper is where the two orderings disagree.
"""
import argparse, csv, json, statistics, sys
from collections import defaultdict

def rows(path):
    with open(path, newline="") as f:
        return [r for r in csv.DictReader(f)]

def num(r, key):
    try:
        return float(r[key])
    except (KeyError, TypeError, ValueError):
        return None

def median_by_bench(path, keys):
    acc = defaultdict(lambda: defaultdict(list))
    for r in rows(path):
        if r.get("notes") == "warmup" or r.get("status") not in (None, "", "ok"):
            continue
        for k in keys:
            v = num(r, "metric_" + k)
            if v is not None:
                acc[r["bench"]][k].append(v)
    return {b: {k: statistics.median(v) for k, v in d.items()} for b, d in acc.items()}

PROTOCOLS = ("stir", "fri", "whir")

# Price of one byte of transaction payload. These are consensus constants, not measurements: EIP-2028 charges
# 16 gas for a non-zero byte and 4 for a zero byte, and EIP-7623 sets a floor of 10 gas per token, where a
# non-zero byte is 4 tokens and a zero byte is 1. A proof is mostly non-zero, but not entirely, and the share
# of zero bytes is measured per protocol in E1 and E2 rather than assumed.
BYTE_PRICE = {"cancun": (16.0, 4.0), "prague": (40.0, 10.0), "glamsterdam": (64.0, 64.0)}  # (non-zero, zero)

# EIP-7825 caps a single transaction at 2^24 gas. A verification above it cannot run in one transaction at all,
# whatever it costs, so the cap is reported beside the price.
TX_GAS_CAP = 2 ** 24

# CPU times are comparable only inside one implementation. STIR and FRI come from the same harness, the same
# arkworks version and the same hash code, so their verifier times may be ranked against each other. WHIR comes
# from a different codebase, so its time is reported but never enters the ordering.
SAME_CODEBASE = ("stir", "fri")

# Execution prices, measured in E4 by switching one kind of work off at a time in a Solidity verifier that
# does the query phase. The two-term law of the first draft (bytes and hash calls only) underpredicted gas by
# 35 percent, because it left out the folding arithmetic and the cost of reading the payload.
EXEC_PRICE = {"hash": 312.94, "folded": 382.57, "word": 163.54}
KEYS = [f"{p}_{m}" for p in PROTOCOLS for m in ("bytes", "bytes_zero", "vhash", "vtime_ms", "phash", "ptime_ms")]

def main():
    a = argparse.ArgumentParser()
    a.add_argument("--e1", required=True)
    a.add_argument("--e2")
    a.add_argument("--e3", required=True)
    a.add_argument("--shapes", help="results/workstation/SHAPES.json, the folded elements per configuration")
    a.add_argument("--out")
    a = a.parse_args()

    shapes = json.load(open(a.shapes)) if a.shapes else {}
    units = median_by_bench(a.e3, ["cancun_byte", "prague_byte", "keccak_level"])
    u = next(iter(units.values()))
    ph = u["keccak_level"]
    # cross-check: the measured slope on random payload must sit just under the non-zero price
    for fork, key in (("cancun", "cancun_byte"), ("prague", "prague_byte")):
        hi = BYTE_PRICE[fork][0]
        if not 0.97 * hi <= u[key] <= hi:
            print(f"warning: measured {key} = {u[key]:.3f} is not just under {hi}", file=sys.stderr)

    work = median_by_bench(a.e1, KEYS)
    if a.e2:
        for bench, m in median_by_bench(a.e2, KEYS).items():
            work.setdefault(bench, {}).update(m)

    missing = set()
    cols = [c for p in PROTOCOLS for c in (f"{p}_gas", f"{p}_vtime_ms")]
    out = [["config", "fork"] + cols + ["gas_winner", "gas_saving_pct", "cpu_winner_same_codebase",
                                        "orderings_disagree", "over_tx_cap"]]
    for bench, m in sorted(work.items()):
        here = [p for p in PROTOCOLS if f"{p}_bytes" in m and f"{p}_vhash" in m]
        if len(here) < 2:
            continue
        for fork, (p_nz, p_z) in BYTE_PRICE.items():
            g = {}
            for p in here:
                b = m[f"{p}_bytes"]
                z = m.get(f"{p}_bytes_zero", 0.0)
                shape = shapes.get(bench, {}).get(p, {})
                folded = shape.get("folded_elements")
                g[p] = (b - z) * p_nz + z * p_z + m[f"{p}_vhash"] * EXEC_PRICE["hash"]
                if folded is not None:
                    g[p] += folded * EXEC_PRICE["folded"] + (b / 32.0) * EXEC_PRICE["word"]
                else:
                    missing.add(p)
            gw = min(g, key=g.get)
            ranked = [p for p in here if p in SAME_CODEBASE and f"{p}_vtime_ms" in m]
            cw = min(ranked, key=lambda p: m[f"{p}_vtime_ms"]) if len(ranked) > 1 else ""
            row = [bench, fork]
            for p in PROTOCOLS:
                row += [f"{g[p]:.0f}" if p in g else "", f"{m[f'{p}_vtime_ms']:.2f}" if f"{p}_vtime_ms" in m else ""]
            disagree = "yes" if cw and gw != cw else ("no" if cw else "")
            over = " ".join(p for p in PROTOCOLS if p in g and g[p] > TX_GAS_CAP)
            row += [gw, f"{100 * (1 - min(g.values()) / max(g.values())):.1f}", cw, disagree, over]
            out.append(row)

    w = csv.writer(open(a.out, "w", newline="") if a.out else sys.stdout)
    w.writerows(out)
    if missing:
        print("warning: no shape for " + ", ".join(sorted(missing)) + ": those columns use bytes and hash calls "
              "only, which E4 showed is a lower bound", file=sys.stderr)
    disagree = sum(1 for r in out[1:] if r[-1] == "yes")
    print(f"configurations where the two orderings disagree: {disagree} of {len(out) - 1}", file=sys.stderr)
    print(f"byte price (non-zero, zero): cancun {BYTE_PRICE['cancun']}, prague {BYTE_PRICE['prague']} "
          f"(EIP-2028, EIP-7623, EIP-7976 for Glamsterdam). Execution prices measured in E4: {EXEC_PRICE['hash']:.2f} gas a hash call, "
          f"{EXEC_PRICE['folded']:.2f} a folded element, {EXEC_PRICE['word']:.2f} a payload word. "
          f"E3 measured {ph:.2f} gas for a bare path hash, which is the lower end of the hash price.\n"
          "WHIR's work is not the work the coefficients were calibrated on: it adds sumcheck rounds, so its "
          "column is an estimate, not a measured prediction.", file=sys.stderr)

if __name__ == "__main__":
    main()
