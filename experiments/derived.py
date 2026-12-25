#!/usr/bin/env python3
"""Derived numbers of the paper, from the files in results/: Tables S7 and S8, and the ratios of Experiments 3 and 4.
   python3 experiments/derived.py
"""
import csv, math, os
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results")
rd = lambda f: list(csv.DictReader(open(f"{R}/{f}")))
RESERVE = 8192            # EIP-7918: a blob costs at least 2^13 gas at the base fee
BLOB = 4096 * 31          # usable bytes per blob: 31 bytes in each field element
G = "tx_7976"             # gas under EIP-7976
sets = ("Ms", "Ls", "XLs")
meta = {s: rd(f"main/e16e_{s}_meta.csv")[0] for s in sets}
tx = {s: rd(f"main/e16e_{s}.csv") for s in sets}
def one(t, d=None, s="XLs"):
    return next(int(r[G]) for r in tx[s] if r["tx"] == t and (d is None or r["detail"] == d))
settle = one("post") + one("settle", "no demands")
pairing = int(rd("pairing/pairing.csv")[0]["tx_7623"])
def accept(blobs, price=1):   # post + settle + 21000 per further blob transaction (6 blobs each) + blob fee
    return settle + 21000 * (math.ceil(blobs / 6) - 1) + blobs * RESERVE * price
print(f"post + settle {settle:,}   pairing check, one public input {pairing:,}\n")
print("Table S8: gas to accept one claim (post + settle + blobs)")
for s in sets:
    b = int(meta[s]["blobs"]); assert b == math.ceil(int(meta[s]["body_bytes"]) / BLOB)
    fixed = accept(b, 0)
    print(f"  {s:4s} blobs {b}  1x {accept(b):,}  10x {accept(b, 10):,}  100x {accept(b, 100):,}"
          f"  equals pairing at {(pairing - fixed) / (b * RESERVE):.2f}x  equals EIP-7623 floor at {(int(meta[s]['floor_7623']) - fixed) / (b * RESERVE):.0f}x")
a = accept(int(meta["XLs"]["blobs"])); w = one("withdraw", "prover after settle")
print(f"  XLs over the pairing check: {100 * (a / pairing - 1):.0f} percent; with one withdrawal per claim {100 * ((a + w) / pairing - 1):.0f} percent; at 10x blob price {accept(int(meta['XLs']['blobs']), 10) / pairing:.1f} times")
commit, worst = one("commitObjection"), max(int(r[G]) for r in tx["XLs"] if r["tx"] == "reveal" and r["ok"] == "1")
hold = sum(int(r[G]) for r in tx["XLs"] if r["tx"] == "watcher_withheld")
front = sum(int(r[G]) for r in tx["XLs"] if r["tx"] == "watcher_withheld_frontrun")
sup = max(int(r[G]) for r in tx["XLs"] if r["tx"] == "supply" and r["detail"].startswith("one "))
m = int(meta["XLs"]["m"])
print("\nTable S7: budget of a watcher at XLs (gas; ether at 10 gwei)")
for n, g in (("body in the blobs: commit + costliest reveal + withdraw", commit + worst + w), ("body withheld, all records demanded", hold),
             ("body withheld, every batch front-run", front), (f"locked deposits: {m} records x {sup:,} (costliest single supply)", m * sup),
             ("prover deposit that repays the second row", 2 * hold)):
    print(f"  {g:>12,}  {g * 1e-8:7.4f}  {n}")
print(f"  a reveal instead of the forfeit adds {commit + worst - one('forfeit', 'refutes the header'):,}")
j = min((r for r in rd("winterfell/e17_all.csv") if r["logn"] == "20" and r["status"] == "ok" and float(r["johnson_bits"]) >= 100), key=lambda r: int(r["proof_bytes"]))
b = math.ceil(1.1 * int(j["proof_bytes"]) / BLOB); f = int(j["eip7623_floor"])   # body taken as a tenth larger than the proof
print(f"\nProduction format: {int(j['proof_bytes']):,} bytes, floor {f:,}; CT-OPV with {b} blobs {accept(b):,}, {f / accept(b):.0f} times cheaper, equal at {(f - settle) / (b * RESERVE):.0f}x the reserve price")
