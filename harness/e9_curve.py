#!/usr/bin/env python3
"""E9: price every grinding level with the four-term cost law of E4 and find the gas-optimal point.

Everything is read from the raw logs the reference implementation itself printed: folding factor,
repetitions per round, proof-of-work bits, proof bytes and their zero share, verifier hash calls and
prover hash calls. Nothing is assumed. folded elements = folding x sum(repetitions), the same identity
SHAPES.json satisfies for the p=106 runs.
"""
import re, sys, glob, os, math, json, csv

HASH, FOLDED, WORD = 312.94, 382.57, 163.54          # measured in E4
BYTE = {"cancun": (16.0, 4.0), "prague": (40.0, 10.0), "glamsterdam": (64.0, 64.0)}
CAP = 2 ** 24

def blocks(text):
    for name in ("STIR", "FRI"):
        m = re.search(r"^=+\n%s\n(.*?)(?=\n=+\n|\Z)" % name, text, re.S | re.M)
        if m:
            yield name.lower(), m.group(1)

def parse(path):
    t = open(path).read()
    hdr = re.search(r"-p (\d+) -d (\d+) .*? -r (\d+)", t)
    psec, deg, rate = int(hdr.group(1)), int(hdr.group(2)), int(hdr.group(3))
    out = []
    for proto, b in blocks(t):
        fold = int(re.search(r"folding_factor: (\d+)", b).group(1))
        reps = re.search(r"Repetitions: \[?([0-9, ]+)\]?", b).group(1)
        reps = [int(x) for x in reps.split(",")]
        pw = re.search(r"PoW bits: \[?([0-9, ]+)\]?", b).group(1)
        pw = [int(x) for x in pw.split(",")]
        nr = int(re.search(r"Number of rounds: (\d+)", b).group(1))
        # FRI prints one repetition count that applies to every query round; STIR prints the list.
        # The number of query rounds is the printed round count plus one, the identity SHAPES.json satisfies.
        if len(reps) == 1 and nr >= 1:
            reps = reps * (nr + 1)
        if len(pw) == 1:
            pw = pw * len(reps)
        by = re.search(r"PROOF_BYTES (\d+) ZERO_BYTES (\d+)", b)
        vh = int(re.search(r"verifier_hashes = (\d+)", b).group(1))
        ph = int(re.search(r"prover_hashes = (\d+)", b).group(1))
        nb, zb = int(by.group(1)), int(by.group(2))
        out.append(dict(deg=deg, rate=rate, psec=psec, g=128 - psec, proto=proto,
                        folding=fold, reps=sum(reps), rounds=len(reps), pow_total=sum(pw),
                        bytes=nb, zero=zb, vhash=vh, phash=ph,
                        folded=fold * sum(reps), words=math.ceil(nb / 32)))
    return out

def gas(r, fork):
    nz, z = BYTE[fork]
    return ((r["bytes"] - r["zero"]) * nz + r["zero"] * z
            + r["vhash"] * HASH + r["folded"] * FOLDED + r["words"] * WORD)

rows = []
for p in sorted(glob.glob(sys.argv[1])):
    try:
        rows += parse(p)
    except Exception as e:
        print("skip", os.path.basename(p), e, file=sys.stderr)
for r in rows:
    for f in BYTE:
        r["gas_" + f] = gas(r, f)

with open(sys.argv[2], "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0]))
    w.writeheader(); w.writerows(sorted(rows, key=lambda r: (r["deg"], r["rate"], r["proto"], r["g"])))
print("wrote", sys.argv[2], len(rows), "rows")

for fork in ("cancun", "glamsterdam"):
    print("\n=== %s ===" % fork)
    print("%-6s %-5s %4s %12s %12s %7s %14s" % ("cfg", "proto", "g*", "gas at g*", "gas at g=0", "cut %", "prover hashes"))
    by = {}
    for r in rows:
        by.setdefault((r["deg"], r["rate"], r["proto"]), []).append(r)
    for k, v in sorted(by.items()):
        v = sorted(v, key=lambda r: r["g"])
        if len(v) < 2: continue
        best = min(v, key=lambda r: r["gas_" + fork]); base = v[0]
        print("d%d_r%d %-5s %4d %12.0f %12.0f %6.1f%% %14d%s" % (
            k[0], k[1], k[2], best["g"], best["gas_" + fork], base["gas_" + fork],
            100 * (1 - best["gas_" + fork] / base["gas_" + fork]), best["phash"],
            "  OVER CAP" if best["gas_" + fork] > CAP else ""))
