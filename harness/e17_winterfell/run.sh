#!/usr/bin/env bash
# E17 driver: builds the winterfell measurement binary and runs it for one trace length.
#   bash harness/e17_winterfell/run.sh build
#   bash harness/e17_winterfell/run.sh <logn> <out dir>        (LAB_PILOT=1: f64q only, remainder 31, 1 verification)
# Writes <out dir>/raw/e17_<logn>.log (the binary's rows) and prints e17_rows / e17_not_ok / e17_done.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
export CARGO_TARGET_DIR="${LAB_DATA:-$HOME/lab-data/pq_verify-experiments}/e17_target"
BIN="$CARGO_TARGET_DIR/release/e17_winterfell"
if [ "$1" = build ]; then
  cd "$HERE"
  rustc --version; cargo --version
  cargo build --release --locked 2>&1 | tail -3
  cargo tree --locked -e normal --depth 1 | head -20
  exit 0
fi
logn=$1; out=$2
if [ "${LAB_PILOT:-0}" = 1 ]; then out="$out/pilot"; fields=f64q; rems=31; reps=1
else fields=f64q,f64c,f128; rems=7,31,127,255; reps=5; fi
mkdir -p "$out/raw"
log="$out/raw/e17_$logn.log"
echo "== e17 logn $logn fields $fields remainders $rems verify reps $reps commit $(git -C "$HERE" rev-parse HEAD) host $(hostname) $(date -Is)" | tee "$log"
echo "== $(rustc --version) / $(cargo --version) / bin sha256 $(sha256sum "$BIN" | cut -c1-64)" | tee -a "$log"
"$BIN" "$logn" "$fields" "$reps" "$rems" | tee -a "$log"
echo "e17_rows $(grep -c '^row,' "$log")"
echo "e17_not_ok $(grep '^row,' "$log" | awk -F, '$11 != "ok"' | wc -l)"
echo "e17_done_logn $logn"
