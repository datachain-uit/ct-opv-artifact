#!/usr/bin/env bash
# Pilot of E9: does the grinding knob move the workload vector, and what does g=32 cost the prover.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e9_grinding_pilot.toml --machine "$LAB_MACHINE"
