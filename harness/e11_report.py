#!/usr/bin/env python3
"""Read the collected E11 surface and state the three things the paper claims.

One, that the folding factor minimising the verifier's hash count is not the
one minimising gas. Two, that the configurations over the per-transaction cap
at the reference defaults come under it once the rate is chosen against gas.
Three, the prover-time against gas frontier the free parameters span.
"""
import csv, collections, sys

CAP = 2 ** 24
DEF_FK, DEF_RATE, DEF_G = 8, 1, 22      # the reference defaults, -r 1 --fk 8 -p 106


def load(path):
    rows = list(csv.DictReader(open(path)))
    for r in rows:
        for k in ("deg", "rate", "g", "fk", "folding", "vhash", "bytes"):
            r[k] = int(r[k])
        for k in ("gas_cancun", "gas_glamsterdam", "prover_s"):
            r[k] = float(r[k])
    return rows


def inversion(rows, proto, fork="gas_glamsterdam", g=20):
    """At each (degree, rate), compare the folding factor each objective picks.

    Keyed by the protocol's own folding factor, which the log reports: STIR folds by
    --sk and FRI by --fk, and the two differ by a factor of two in this grid, so
    keying by the bench's fk would print STIR's choice at half its real value.
    """
    by = collections.defaultdict(dict)
    for r in rows:
        if r["proto"] == proto and r["g"] == g:
            by[(r["deg"], r["rate"])][r["folding"]] = r
    out = []
    for key in sorted(by):
        d = by[key]
        if len(d) < 3:
            continue
        kH = min(d, key=lambda k: d[k]["vhash"])
        kB = min(d, key=lambda k: d[k]["bytes"])
        kG = min(d, key=lambda k: d[k][fork])
        out.append((key, kH, kB, kG, d[kH][fork] / d[kG][fork], d[kB][fork] / d[kG][fork], d))
    return out


def pareto(pts):
    """pts: list of (prover_s, gas, label). Keep the non-dominated ones."""
    best = []
    for p in sorted(pts):
        if not best or p[1] < best[-1][1] - 1e-9:
            best.append(p)
    return best


def main():
    rows = load(sys.argv[1])
    fork = sys.argv[2] if len(sys.argv) > 2 else "gas_glamsterdam"
    print("%d diem, %d bac, %d ti le, %d he so gap, %d muc nghien" % (
        len(rows), len({r["deg"] for r in rows}), len({r["rate"] for r in rows}),
        len({r["fk"] for r in rows}), len({r["g"] for r in rows})))

    for proto in ("fri", "stir"):
        inv = inversion(rows, proto, fork)
        n = sum(1 for x in inv if x[1] != x[3])
        nb = sum(1 for x in inv if x[2] != x[3])
        print("\n=== %s: chon he so gap theo chi tieu nao (nghien 20 bit) ===" % proto.upper())
        print("%-11s %8s %8s %8s %10s" % ("cau hinh", "it bam", "it byte", "it gas", "gia cua it bam"))
        for (deg, rate), kH, kB, kG, rH, rB, d in inv:
            print("d%d_rate%d   k=%-6d k=%-6d k=%-6d %9.2fx %s" % (
                deg, rate, kH, kB, kG, rH, "<- lech" if kH != kG else ""))
        if inv:
            print("  lech theo so lan bam: %d/%d, dat nhat %.2f lan" % (n, len(inv), max(x[4] for x in inv)))
            print("  lech theo so byte:    %d/%d, dat nhat %.2f lan" % (nb, len(inv), max(x[5] for x in inv)))

    print("\n=== tran EIP-7825: mac dinh so voi chon ti le theo gas ===")
    print("%-9s %5s %13s %8s %13s %8s %9s" % ("bac", "proto", "mac dinh", "tran", "tot nhat", "tran", "prover"))
    for proto in ("fri", "stir"):
        for deg in sorted({r["deg"] for r in rows}):
            cand = [r for r in rows if r["proto"] == proto and r["deg"] == deg]
            dflt = [r for r in cand if r["rate"] == DEF_RATE and r["fk"] == DEF_FK and r["g"] == 20]
            if not dflt:
                continue
            dflt = dflt[0]
            under = [r for r in cand if r[fork] <= CAP]
            if not under:
                print("2^%-7d %5s %13.0f %8s %13s" % (deg, proto, dflt[fork], "VUOT", "khong co diem nao duoi tran"))
                continue
            best = min(under, key=lambda r: r["prover_s"])
            print("2^%-7d %5s %13.0f %8s %13.0f %7.0f%% %6.1fx  (ti le 1/2^%d, fk=%d, g=%d)" % (
                deg, proto, dflt[fork], "VUOT" if dflt[fork] > CAP else "duoi",
                best[fork], 100 * best[fork] / CAP, best["prover_s"] / dflt["prover_s"],
                best["rate"], best["fk"], best["g"]))

    print("\n=== bien gioi Pareto, thoi gian chung minh doi gas ===")
    for deg in sorted({r["deg"] for r in rows}):
        for proto in ("fri", "stir"):
            pts = [(r["prover_s"], r[fork], "1/2^%d k%d g%d" % (r["rate"], r["folding"], r["g"]))
                   for r in rows if r["deg"] == deg and r["proto"] == proto]
            if not pts:
                continue
            f = pareto(pts)
            print("2^%d %s: %d diem -> %d tren bien gioi | re nhat %.2f M gas o %.1f s | nhanh nhat %.2f M o %.1f s"
                  % (deg, proto, len(pts), len(f), f[-1][1] / 1e6, f[-1][0], f[0][1] / 1e6, f[0][0]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
