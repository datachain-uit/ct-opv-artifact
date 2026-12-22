#!/usr/bin/env python3
"""Read the protocol parameters the harnesses print and count the work a contract would do.

The cost law needs three counts per configuration: hash calls (the harness reports them), folded field
elements, and payload words. The folded elements are the queries of every round times the folding factor,
which both harnesses print: STIR and FRI as "Repetitions" with "folding_factor", WHIR as "samples" per round
with the folding factor in the commit line.
"""
import json, re, sys
from pathlib import Path

def stir_fri(text):
    out = {}
    blocks = text.split("=========================================")
    for blk in blocks:
        name = "stir" if blk.strip().startswith("STIR") else ("fri" if blk.strip().startswith("FRI") else None)
        if name is None:
            continue
        k = re.search(r"folding_factor: (\d+)", blk)
        reps = re.search(r"Repetitions: \[([0-9, ]+)\]", blk) or re.search(r"Repetitions: (\d+)", blk)
        rounds = re.search(r"Number of rounds: (\d+)", blk)
        if not (k and reps and rounds):
            continue
        k = int(k.group(1))
        if "," in reps.group(1):
            r = [int(x) for x in reps.group(1).split(",")]
        else:
            r = [int(reps.group(1))] * (int(rounds.group(1)) + 1)
        out[name] = {"folding": k, "queries": r, "folded_elements": sum(q * k for q in r)}
    return out

def whir(text):
    k = re.search(r"commit\s+size \d+×\d+/(\d+)", text)
    samples = [int(m) for m in re.findall(r"samples (\d+) in-domain", text)]
    if not (k and samples):
        return {}
    k = int(k.group(1))
    return {"whir": {"folding": k, "queries": samples, "folded_elements": sum(q * k for q in samples)}}

def main():
    out = {}
    for d, fn in (("E1", stir_fri), ("E2", whir)):
        for p in sorted(Path(f"results/workstation/{d}/raw").glob("d*_r*.log")):
            cfg = p.stem.replace("_r", "_rate")
            out.setdefault(cfg, {}).update(fn(p.read_text()))
    json.dump(out, sys.stdout, indent=1, sort_keys=True)

if __name__ == "__main__":
    main()
