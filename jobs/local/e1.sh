#!/usr/bin/env bash
# Full run of E1: workload vector of STIR and FRI at matched parameters.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e1_stir_fri.toml --machine "$LAB_MACHINE"
