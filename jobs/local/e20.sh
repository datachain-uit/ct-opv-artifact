#!/usr/bin/env bash
# E20: provable FRI query-phase security of E16's sets against classical and quantum provers (analytic, seconds).
# Pilot first, then the full run, both from the same frozen worktree (common.sh freezes the commit once).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e20_qsec.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e20_qsec.toml --machine "$LAB_MACHINE" "$@"
