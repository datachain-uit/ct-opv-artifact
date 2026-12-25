#!/usr/bin/env python3
"""E20: provable soundness of the FRI query phase of E16's parameter sets against classical and quantum provers.

Bound used (Block, Garreta, Katz, Thaler, Tiwari, Zajac, ASIACRYPT 2023, Theorem 6 and Corollary 4):
  round-by-round error   e_rbr = max{ (m+1/2)^7 |L0|^2 / (3 rho^(3/2) |F|) , (1-delta)^t },
                         for an integer m >= 3, eta in (0, sqrt(rho)/(2m)), delta in (0, 1 - sqrt(rho) - eta);
  classical, Fiat-Shamir e_fs(Q) = Q e_rbr + 3(Q^2+1)/2^kappa      (adaptive soundness, Q oracle queries);
  quantum                Theta(Q e_fs(Q))                            (constant of Theta taken as 1 here).
Block et al. state it for binary FRI over a multiplicative subgroup; E16's FRI folds by k = 2^kappa_fold over a coset and
sends a final polynomial. We use the same form and multiply the folding-phase term by k*M as slack for the k-ary folds;
the query-phase term (1-delta)^t is unchanged. Grinding is not in the bound; the 'heuristic' columns add g bits
(classical) and g/2 bits (Grover, quantum). Field: BLS12-381 scalar field; hash output kappa = 256 bits (Keccak-256).
Reported 'bits' = log2 of the number of oracle queries at which the bound reaches 1/2.
Usage: python3 experiments/quantum_level.py <set> <E16 dir> <out dir>
"""
import csv, hashlib, math, sys, os

R = 52435875175126190479447740508185965837690552500527637822603658699938581184513
LOG2F = math.log2(R)
KAPPA = 256


def lse2(a, b):  # log2(2^a + 2^b)
    hi, lo = max(a, b), min(a, b)
    return hi + math.log2(1 + 2 ** (lo - hi))


def rbr_log2(logN, rho, t, k, M):
    """log2 of the round-by-round error, minimized over all integers m >= 3. The query term falls with m and the
    folding term rises, so the minimum of their maximum lies at the first m where the folding term is the larger, or just before."""
    def terms(m):
        eta = math.sqrt(rho) / (2 * m) * (1 - 1e-12)
        q = t * math.log2(math.sqrt(rho) + eta)                       # (1-delta)^t with delta -> 1 - sqrt(rho) - eta
        c = (7 * math.log2(m + 0.5) + 2 * logN - math.log2(3) - 1.5 * math.log2(rho) - LOG2F
             + math.log2(k * M))                                       # folding-phase term with k*M slack
        return q, c
    lo, hi = 3, 10 ** 9
    while lo < hi:
        mid = (lo + hi) // 2
        q, c = terms(mid)
        if c >= q: hi = mid
        else: lo = mid + 1
    best = min((max(terms(m)), m) for m in {max(3, lo - 1), lo})
    q, c = terms(best[1])
    return best[0], best[1], q, c


def solve(f, lo=0.0, hi=400.0):  # smallest q with f(q) >= -1 (bound >= 1/2); f increasing
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) >= -1:
            hi = mid
        else:
            lo = mid
    return hi


def levels(lam, logc=0.0):
    fs = lambda q: lse2(q - lam, math.log2(3) + lse2(2 * q, 0) - KAPPA)   # log2 e_fs(2^q)
    return solve(fs), solve(lambda q: q + fs(q) + logc)                  # quantum: C Q e_fs(Q), log2 C = logc


def main():
    s, e16, out = sys.argv[1], sys.argv[2], sys.argv[3]
    logc = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0              # E27: log2 of the constant of the quantum Theta
    path = os.path.join(e16, f"e16e_{s}_meta.csv")
    raw = open(path, "rb").read()
    r = next(csv.DictReader(raw.decode().splitlines()))
    num, den = r["rho"].split("/")
    rho = int(num) / int(den)
    logN = math.log2(int(r["N"]))
    t, g, k, M = int(r["t"]), int(r["g"]), 2 ** int(r["kappa"]), int(r["M"])
    v, m, q, c = rbr_log2(logN, rho, t, k, M)
    lam = -v
    bc, bq = levels(lam, logc)
    cap = levels(10 ** 6, logc)[1]                                                  # quantum level when only the hash term remains
    target = 80.0
    t80 = next(tt for tt in range(1, 2000) if levels(-rbr_log2(logN, rho, tt, k, M)[0], logc)[1] + g / 2 >= target)
    johnson_gap = abs(lam + g - float(r["johnson_bits"]))
    row = dict(set=s, log2_quantum_constant=logc, rho=r["rho"], N=r["N"], t=t, g=g, fold=k, M=M, m_opt=m, query_term_bits=round(-q, 2),
               fold_term_bits=round(-c, 2), rbr_bits=round(lam, 2), classical_bits=round(bc, 2),
               quantum_bits=round(bq, 2), classical_bits_with_grinding=round(bc + g, 2),
               quantum_bits_with_grinding=round(bq + g / 2, 2), quantum_cap_bits=round(cap, 2),
               t_for_80_quantum_bits=t80, e16_johnson_bits=r["johnson_bits"], johnson_gap=round(johnson_gap, 3),
               e16_meta_sha256=hashlib.sha256(raw).hexdigest())
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, f"e20_{s}.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(row)); w.writeheader(); w.writerow(row)
    for kk, vv in row.items():
        print(f"e20_{kk} {vv}")
    print(f"e20_johnson_mismatch {int(johnson_gap > 1.0)}")
    print(f"e20_fold_term_dominates {int(c > q)}")
    print("e20_done 1")


if __name__ == "__main__":
    main()
