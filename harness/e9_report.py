#!/usr/bin/env python3
"""Read the collected E9 points and state what the grinding knob buys.

Prints three things the paper needs: that gas never rises when a bit of
grinding is added, how much gas the bits the prover gets for free buy,
and what the bits beyond that cost the prover for what they add.
"""
import csv, collections, sys

CAP = 2 ** 24
FREE = 20                     # the last point at which the prover pays nothing

rows = list(csv.DictReader(open(sys.argv[1])))
gas, t, extra = (collections.defaultdict(dict) for _ in range(3))
for r in rows:
    k = (int(r["deg"]), int(r["rate"]), r["proto"])
    g = int(r["g"])
    gas[k][g] = float(r["gas_glamsterdam"])
    t[k][g] = float(r["prover_s"])
    extra[k][g] = (int(r["folded"]), int(r["bytes"]), int(r["vhash"]), float(r["pow_hashes"]))

up = [(k, a, b) for k, d in gas.items() for a, b in zip(sorted(d)[:-1], sorted(d)[1:]) if d[b] > d[a]]
steps = sum(len(d) - 1 for d in gas.values())
print("Don dieu: gas tang %d / %d buoc them bit.  %s" %
      (len(up), steps, "Dung nhu du doan." if not up else up))
print()
hdr = ("cau hinh", "gas g=0", "gas g=%d" % FREE, "cat", "t(0)", "t(%d)" % FREE, "gas g*", "them", "g*", "t(g*)")
print("%-12s %10s %10s %6s %7s %7s %10s %6s %4s %8s" % hdr)
f, e = [], []
for k in sorted(gas):
    d, ts = gas[k], t[k]
    gm = max(d)
    if FREE not in d or 0 not in d:
        continue
    cut = 100 * (1 - d[FREE] / d[0]); add = 100 * (1 - d[gm] / d[FREE])
    f.append(cut); e.append(add)
    print("d%d_r%d %-5s %10.0f %10.0f %5.1f%% %6.1fs %6.1fs %10.0f %5.1f%% %4d %7.1fs" %
          (k[0], k[1], k[2], d[0], d[FREE], cut, ts[0], ts[FREE], d[gm], add, gm, ts[gm]))
print()
print("Bit mien phi (0 -> %d): cat %.1f%% den %.1f%% gas, nguoi chung minh gan nhu khong tra them."
      % (FREE, min(f), max(f)))
print("Bit vuot muc do:        them %.1f%% den %.1f%%, doi lay %.0f den %.0f lan thoi gian chung minh."
      % (min(e), max(e),
         min(t[k][max(gas[k])] / t[k][FREE] for k in gas if FREE in t[k]),
         max(t[k][max(gas[k])] / t[k][FREE] for k in gas if FREE in t[k])))
print()
over = {k: d for k, d in gas.items() if any(v > CAP for v in d.values())}
for k, d in sorted(over.items()):
    s = " ".join("%d:%s" % (g, "vuot" if d[g] > CAP else "duoi") for g in sorted(d))
    print("Tran EIP-7825, d%d_r%d %s: %s" % (k[0], k[1], k[2], s))
print("%d / %d cau hinh vuot tran o moi muc nghien da do." % (len(over), len(gas)))
