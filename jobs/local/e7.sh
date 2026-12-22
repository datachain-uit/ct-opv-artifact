#!/usr/bin/env bash
# E7: the gas of VETO, the optimistic path and one objection per predicate.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e7_veto.toml --machine "$LAB_MACHINE" "$@"
