#!/usr/bin/env bash
# E2 pilot and full run in one frozen copy (see jobs/local/e1_all.sh for why they must share a commit).
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e2_whir.toml --machine "$LAB_MACHINE" --pilot
python3 harness/bench.py run specs/e2_whir.toml --machine "$LAB_MACHINE"
