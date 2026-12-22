#!/usr/bin/env bash
# E17: proof sizes of a production-format STARK (winterfell) for the E16 computation. Pilot first, then the full run,
# both from the same frozen worktree (common.sh freezes the commit once).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e17_winterfell.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e17_winterfell.toml --machine "$LAB_MACHINE" "$@"
