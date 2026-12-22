#!/usr/bin/env bash
# E16: VetoStark, an optimistic verifier for a complete STARK (AIR, DEEP-ALI, OOD, public inputs, FRI). Pilot first, then
# the full run, both from the same frozen worktree (common.sh freezes the commit once; the pilot record is keyed by
# spec and commit, so the full run finds it).
source "$(dirname "$0")/../common.sh"
require_clean
node harness/stark/gen_rc.mjs check
python3 harness/bench.py run specs/e16_stark.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e16_stark.toml --machine "$LAB_MACHINE" "$@"
