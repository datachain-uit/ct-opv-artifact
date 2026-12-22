#!/usr/bin/env python3
"""How far off is the hash budget a system designer would write down?

Queries times path depth, summed over rounds, is the natural way to size the hash work of a FRI-style
verifier. A Merkle multiproof shares nodes between queries, so the real count is lower. This compares the
two on the measured configurations, with the path length of each round taken from the degree, the folding
factor and that round's rate, all printed by the harness.
"""
import glob, math, re, statistics as st

def main():
    rows = []
    for path in sorted(glob.glob("results/workstation/E1/raw/d*_r*.log")):
        text = open(path).read()
        cfg = path.split("/")[-1][:-4]
        for blk in text.split("=" * 41):
            name = "stir" if blk.strip().startswith("STIR") else ("fri" if blk.strip().startswith("FRI") else None)
            if name is None:
                continue
            degree = int(re.search(r"Starting degree: 2\^(\d+)", blk).group(1))
            k = int(math.log2(int(re.search(r"folding_factor: (\d+)", blk).group(1))))
            nrounds = int(re.search(r"Number of rounds: (\d+)", blk).group(1))
            reps_m = re.search(r"Repetitions: \[([0-9, ]+)\]", blk) or re.search(r"Repetitions: (\d+)", blk)
            reps = ([int(x) for x in reps_m.group(1).split(",")] if "," in reps_m.group(1)
                    else [int(reps_m.group(1))] * (nrounds + 1))
            rates_m = re.search(r"Rates: ([^\n]+)", blk)
            rates = ([int(x.strip().split("^-")[1]) for x in rates_m.group(1).split(",")] if rates_m
                     else [int(re.search(r"Starting rate: 2\^-(\d+)", blk).group(1))] * len(reps))
            rates = (rates + [rates[-1]] * len(reps))[:len(reps)]
            naive = sum(q * (1 + max(degree - r * k + rates[r] - k, 0)) for r, q in enumerate(reps))
            measured = int(re.search(r"verifier_hashes = (\d+)", blk).group(1))
            rows.append((cfg, name, naive, measured, naive / measured))

    print("config,protocol,naive_hash_calls,measured_hash_calls,overestimate")
    for r in rows:
        print(f"{r[0]},{r[1]},{r[2]},{r[3]},{r[4]:.3f}")
    for name in ("stir", "fri"):
        v = [r[4] for r in rows if r[1] == name]
        print(f"# {name}: median {st.median(v):.2f}x, {min(v):.2f} to {max(v):.2f}")

if __name__ == "__main__":
    main()
