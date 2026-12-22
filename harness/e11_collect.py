#!/usr/bin/env python3
"""Collect the E11 cost surface from a guarded run and price every point.

A run's harness CSV is authoritative for the workload counters it
captures: proof bytes, zero bytes, verifier hashes, prover hashes.  It
does not capture the two shape fields the four-term cost law needs --
the folding factor and how many queries each round repeats -- so those
come from the raw log the bench wrote.  Reading both files is also the
check.  A raw log left behind by an earlier, abandoned run carries
different counters from the CSV beside it, and this script stops rather
than price a point whose shape came from one run and whose byte count
came from another.

Usage: e11_collect.py <results/<machine>/E11> <stamp> [stamp ...] > out.csv
"""
import csv, glob, os, re, sys

# Prices fitted in E4 and recorded in results/<machine>/MODEL.csv.
P_HASH, P_FOLD, P_WORD = 312.94, 382.57, 163.54
SCHED = {"cancun": (16, 4), "prague": (16, 4), "glamsterdam": (64, 64)}
CAP = 2 ** 24                       # EIP-7825 transaction gas cap


def dur(s):
    m = re.match(r"([\d.]+)(ms|s|us|\u00b5s)$", s)
    v = float(m[1])
    return v / 1e3 if m[2] == "ms" else (v / 1e6 if m[2] != "s" else v)


def ints(s):
    return [int(x) for x in re.findall(r"\d+", s)]


def parse_block(block, proto):
    """One protocol's section of a raw log."""
    d = {}
    d["rounds"] = int(re.search(r"Number of rounds: (\d+)", block)[1])
    d["folding"] = int(re.search(r"folding_factor: (\d+)", block)[1])
    reps = ints(re.search(r"Repetitions: (.+)", block)[1])
    pw = ints(re.search(r"PoW bits: (.+)", block)[1])
    # FRI prints one repetition count and one PoW figure that apply to every
    # query round; STIR prints the list.  The number of query rounds is the
    # printed round count plus one -- the identity the shapes of E4 satisfy.
    if len(reps) == 1:
        reps = reps * (d["rounds"] + 1)
    if len(pw) == 1:
        pw = pw * (d["rounds"] + 1)
    d["reps"] = reps
    d["pow"] = pw
    d["folded"] = d["folding"] * sum(reps)
    d["pow_work"] = sum(2.0 ** b for b in pw)      # expected grinding hashes
    by = re.search(r"PROOF_BYTES (\d+) ZERO_BYTES (\d+)", block)
    d["bytes"], d["zero"] = int(by[1]), int(by[2])
    d["phash"] = int(re.search(r"prover_hashes = (\d+)", block)[1])
    d["vhash"] = int(re.search(r"verifier_hashes = (\d+)", block)[1])
    d["prover_s"] = dur(re.search(proto + r"_prover_time\.elapsed\(\) = (\S+)", block)[1])
    return d


def price(d, nz_price, z_price):
    b, z = d["bytes"], d["zero"]
    return ((b - z) * nz_price + z * z_price
            + d["vhash"] * P_HASH + d["folded"] * P_FOLD
            + (b / 32.0) * P_WORD)


def main():
    root, stamps = sys.argv[1], sys.argv[2:]
    w = csv.writer(sys.stdout)
    w.writerow(["run", "bench", "deg", "rate", "psec", "g", "fk", "sk", "proto", "rounds",
                "folding", "reps", "pow_bits", "folded", "pow_hashes", "bytes",
                "zero", "words_ceil", "vhash", "phash", "prover_s",
                "gas_cancun", "gas_prague", "gas_glamsterdam", "over_cap"])
    n = 0
    for stamp in stamps:
        # A stamp names the per-bench CSVs a full run writes; a path names one
        # combined CSV, the shape a pilot pass writes, holding every bench.
        paths = ([stamp] if stamp.endswith(".csv")
                 else sorted(glob.glob(os.path.join(root, stamp + "_*.csv"))))
        for cp in paths:
            for r in csv.DictReader(open(cp)):
                if r["status"] != "ok":
                    print("BO QUA %s status=%s" % (r["bench"], r["status"]), file=sys.stderr)
                    continue
                deg = int(r["param_degree"]); rate = int(r["param_rate"]); psec = int(r["param_psec"])
                fk = int(r["param_fk"]); sk = int(r["param_sk"])
                log = os.path.join(root, "raw", "d%d_r%d_p%d_k%d.log" % (deg, rate, psec, fk))
                if not os.path.exists(log):
                    sys.exit("thieu log %s cho bench %s" % (log, r["bench"]))
                body = open(log).read()
                blocks = {}
                for part in re.split(r"=+\n", body):
                    head = part.strip().split("\n", 1)[0].strip()
                    if head in ("STIR", "FRI"):
                        blocks[head.lower()] = part
                if set(blocks) != {"stir", "fri"}:
                    sys.exit("log %s khong co du hai khoi STIR/FRI" % log)
                for proto in ("stir", "fri"):
                    d = parse_block(blocks[proto], proto)
                    # The provenance check: the log beside this CSV must be the
                    # log this bench wrote, not one an earlier run left behind.
                    for field, got in (("bytes", d["bytes"]), ("bytes_zero", d["zero"]),
                                       ("vhash", d["vhash"]), ("phash", d["phash"])):
                        want = int(r["metric_%s_%s" % (proto, field)])
                        if want != got:
                            sys.exit("LECH NGUON: %s %s %s, CSV=%d log=%d "
                                     "(log cu cua lan chay khac?)"
                                     % (r["bench"], proto, field, want, got))
                    g = {k: price(d, *v) for k, v in SCHED.items()}
                    w.writerow([r["run_id"], r["bench"], deg, rate, psec, 128 - psec, fk, sk, proto,
                                d["rounds"], d["folding"], " ".join(map(str, d["reps"])),
                                " ".join(map(str, d["pow"])), d["folded"],
                                "%.0f" % d["pow_work"], d["bytes"], d["zero"],
                                -(-d["bytes"] // 32), d["vhash"], d["phash"],
                                "%.3f" % d["prover_s"],
                                "%.0f" % g["cancun"], "%.0f" % g["prague"],
                                "%.0f" % g["glamsterdam"], int(g["glamsterdam"] > CAP)])
                    n += 1
    print("%d diem" % n, file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())

# Note on words: the fourth term of the cost law is priced on bytes/32 exactly,
# the quantity E4 fitted and results/<machine>/MODEL.csv reproduces.  The
# words_ceil column rounds up and is for reading only; it prices nothing.
