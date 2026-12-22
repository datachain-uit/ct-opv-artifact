#!/usr/bin/env bash
# E1 pilot and full run in one job. They must share a commit: the agent commits results every five minutes, so a
# pilot run in the live clone is invalidated before the full run starts. Inside the frozen copy HEAD does not move.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e1_stir_fri.toml --machine "$LAB_MACHINE" --pilot
python3 harness/bench.py run specs/e1_stir_fri.toml --machine "$LAB_MACHINE"
