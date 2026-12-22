#!/usr/bin/env bash
# Full run of E9: gas-optimal grinding at a fixed claimed security of 128 bits.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e9_grinding.toml --machine "$LAB_MACHINE"
