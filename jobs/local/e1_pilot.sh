#!/usr/bin/env bash
# Pilot of E1: one repetition of every cell, to check the harness, the parsing and the time budget.
source "$(dirname "$0")/../common.sh"
require_clean
python3 harness/bench.py run specs/e1_stir_fri.toml --machine "$LAB_MACHINE" --pilot
