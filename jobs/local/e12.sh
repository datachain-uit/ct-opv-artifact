#!/usr/bin/env bash
# E12: VETO v2 against a real FRI low-degree test. Pilot first, then the full run, both from the same frozen worktree
# (common.sh freezes the commit once; the pilot record is keyed by spec and commit, so the full run finds it).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e12_veto2.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e12_veto2.toml --machine "$LAB_MACHINE" "$@"
