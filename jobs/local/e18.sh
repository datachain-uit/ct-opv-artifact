#!/usr/bin/env bash
# E18: E16b/E16c (mutations, cheating provers, adversarial reveals) at XLs. Pilot first, then the full run, both from
# the same frozen worktree (common.sh freezes the commit once).
source "$(dirname "$0")/../common.sh"
require_clean
node harness/stark/gen_rc.mjs check
python3 harness/bench.py run specs/e18_xls.toml --pilot --machine "$LAB_MACHINE"
python3 harness/bench.py run specs/e18_xls.toml --machine "$LAB_MACHINE" "$@"
