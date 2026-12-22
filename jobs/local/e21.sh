#!/usr/bin/env bash
# E21: front-running the demand-supply game of VetoStark (Ms, Ls). Pilot first, then the full run, same frozen commit.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e21_frontrun.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e21_frontrun.toml --machine "$LAB_MACHINE" "$@"
