#!/usr/bin/env bash
# E8: the pre-registered threshold test of SQ2. Pilot first, then the full sweep, from the same frozen commit.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e8_mutations.toml --machine "$LAB_MACHINE" "$@"
