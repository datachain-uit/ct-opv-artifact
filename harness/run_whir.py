#!/usr/bin/env python3
"""Run the WHIR authors' harness once and print one clean metric per line.

Parameters are matched to the STIR harness: 128 bits of security, 22 bits of grinding (STIR's harness runs
protocol security 106 under the same 128), the capacity decoding regime that matches STIR's conjectured
soundness, the same 192-bit field, and keccak Merkle trees, which is the hash an EVM charges for.

WHIR proves an evaluation of a multilinear polynomial, so its proof carries more than the bare proximity test
of the STIR harness. The numbers are therefore comparable as deployed verification work, not as the same object.
"""
import argparse, os, re, subprocess, sys

DUR = re.compile(r"([0-9.]+)(ns|\u00b5s|us|ms|s)\b")
SCALE = {"ns": 1e-6, "\u00b5s": 1e-3, "us": 1e-3, "ms": 1.0, "s": 1e3}

def ms(text):
    m = DUR.search(text)
    return None if m is None else float(m.group(1)) * SCALE[m.group(2)]

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--bin", required=True)
    p.add_argument("--degree", type=int, required=True)
    p.add_argument("--rate", type=int, required=True)
    p.add_argument("--security", type=int, default=128)
    p.add_argument("--pow-bits", type=int, default=22)
    p.add_argument("--reps", type=int, default=20)
    p.add_argument("--raw")
    a = p.parse_args()

    cmd = [a.bin, "-d", str(a.degree), "-r", str(a.rate), "-l", str(a.security), "-p", str(a.pow_bits),
           "--decoding-regime", "Capacity", "-f", "Field192", "--hash", "Keccak", "--reps", str(a.reps)]
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if a.raw:
        os.makedirs(os.path.dirname(a.raw), exist_ok=True)
        with open(a.raw, "w") as f:
            f.write(" ".join(cmd) + "\n\n" + r.stdout)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-4000:])
        return r.returncode

    out = {}
    for line in r.stdout.splitlines():
        if line.startswith("Proof bytes:"):
            out["whir_bytes"] = int(line.split(":")[1])
        elif line.startswith("Zero bytes:"):
            out["whir_bytes_zero"] = int(line.split(":")[1])
        elif line.startswith("Verifier hashes:"):
            out["whir_vhash"] = int(line.split(":")[1])
        elif line.startswith("Verifier time:"):
            out["whir_vtime_ms"] = ms(line)
        elif line.startswith("Prover time:") and "=" in line:
            out["whir_ptime_ms"] = ms(line.rsplit("=", 1)[1])
    if "whir_bytes" not in out or "whir_vhash" not in out:
        sys.stderr.write("the patched counters are missing: apply harness/patches/whir-exact-counters.patch\n")
        return 2
    for k, v in out.items():
        print(f"{k} {v:.3f}" if k.endswith("_ms") else f"{k} {v}")
    print(f"degree {a.degree}")
    print(f"rate {a.rate}")
    print("harness_ok 1")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
