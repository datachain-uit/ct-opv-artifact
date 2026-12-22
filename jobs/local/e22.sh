#!/usr/bin/env bash
# E22: quantum-level rerun. Pilot first, then the full run, same frozen commit.
source "$(dirname "$0")/../common.sh"
require_clean
node harness/stark/gen_rc.mjs check
python3 harness/bench.py run specs/e22_stark_q.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e22_stark_q.toml --machine "$LAB_MACHINE" "$@"
