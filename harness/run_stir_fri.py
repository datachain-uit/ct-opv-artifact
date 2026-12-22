#!/usr/bin/env python3
"""Run the STIR authors' harness once and print one clean metric per line.

The harness prints both protocols with dbg! (stderr) under the same labels, so the two streams are merged so that
order is kept, and the output is split at the FRI banner before the numbers are read. Nothing is computed here: every number is copied from the harness.
"""
import argparse, os, re, subprocess, sys

DUR = re.compile(r"([0-9.]+)(ns|µs|us|ms|s)\b")
SCALE = {"ns": 1e-6, "µs": 1e-3, "us": 1e-3, "ms": 1.0, "s": 1e3}

def ms(text):
    m = DUR.search(text)
    return None if m is None else float(m.group(1)) * SCALE[m.group(2)]

def grab(block):
    out = {}
    for line in block:
        if "serialized_size" in line and "=" in line:
            out["bytes"] = int(line.rsplit("=", 1)[1].strip())
        elif "prover_hashes =" in line:
            out["phash"] = int(line.rsplit("=", 1)[1].strip())
        elif line.startswith("PROOF_BYTES"):
            parts = line.split()
            out["bytes_exact"] = int(parts[1])
            out["bytes_zero"] = int(parts[3])
        elif "verifier_hashes =" in line:
            out["vhash"] = int(line.rsplit("=", 1)[1].strip())
        elif "prover_time.elapsed()" in line:
            out["ptime_ms"] = ms(line.rsplit("=", 1)[1])
        elif "verifier_time.elapsed()" in line:
            out["vtime_ms"] = ms(line.rsplit("=", 1)[1])
    return out

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--bin", required=True)
    p.add_argument("--degree", type=int, required=True)
    p.add_argument("--rate", type=int, required=True)
    p.add_argument("--final-degree", type=int, default=6)
    p.add_argument("--security", type=int, default=128)
    p.add_argument("--protocol-security", type=int, default=106)
    p.add_argument("--reps", type=int, default=50)
    p.add_argument("--sk", type=int, default=16)
    p.add_argument("--fk", type=int, default=8)
    p.add_argument("--raw")
    a = p.parse_args()

    cmd = [a.bin, "-l", str(a.security), "-p", str(a.protocol_security), "-d", str(a.degree),
           "-f", str(a.final_degree), "-r", str(a.rate), "--reps", str(a.reps),
           "--sk", str(a.sk), "--fk", str(a.fk)]
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    text = r.stdout
    if a.raw:
        os.makedirs(os.path.dirname(a.raw), exist_ok=True)
        with open(a.raw, "w") as f:
            f.write(" ".join(cmd) + "\n\n" + text)
    if r.returncode != 0:
        sys.stderr.write(text[-4000:])
        return r.returncode

    lines = text.splitlines()
    cut = next((i for i, l in enumerate(lines) if l.strip() == "FRI"), None)
    if cut is None:
        sys.stderr.write("no FRI banner in the harness output\n")
        return 2
    for tag, block in (("stir", lines[:cut]), ("fri", lines[cut:])):
        for key, value in grab(block).items():
            if value is not None:
                print(f"{tag}_{key} {value:.3f}" if key.endswith("_ms") else f"{tag}_{key} {value}")
    print(f"degree {a.degree}")
    print(f"rate {a.rate}")
    print("harness_ok 1")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
