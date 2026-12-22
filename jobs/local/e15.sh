#!/usr/bin/env bash
# E15: VetoV3 (pull payments, commit-reveal objections, split bond, demands bounded by the original deadline). Pilot
# first, then the full run, both from the same frozen worktree (common.sh freezes the commit once; the pilot record is
# keyed by spec and commit, so the full run finds it).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e15_v3.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e15_v3.toml --machine "$LAB_MACHINE" "$@"
