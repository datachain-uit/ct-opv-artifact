#!/usr/bin/env bash
# E3: unit prices of the cost model on the pinned EVM.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e3_evm_units.toml --machine "$LAB_MACHINE"
