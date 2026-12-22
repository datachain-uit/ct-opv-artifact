#!/usr/bin/env bash
# E19: VetoStarkW, the E16 construction for an AIR of width W = 8. Pilot first, then the full run, both from the same
# frozen worktree (common.sh freezes the commit once).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e19_wide.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e19_wide.toml --machine "$LAB_MACHINE" "$@"
