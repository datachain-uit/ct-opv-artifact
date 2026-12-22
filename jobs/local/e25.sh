#!/usr/bin/env bash
# E25: quantum-level rerun. Pilot first, then the full run, same frozen commit.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e25_frontrun_q.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e25_frontrun_q.toml --machine "$LAB_MACHINE" "$@"
