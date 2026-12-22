#!/usr/bin/env bash
# E14: the data-availability game of VetoV2DA. Pilot first, then the full run, both from the same frozen worktree
# (common.sh freezes the commit once; the pilot record is keyed by spec and commit, so the full run finds it).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e14_da.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e14_da.toml --machine "$LAB_MACHINE" "$@"
