#!/bin/bash
# E11: the on-chain cost surface. Pilot then full run in one frozen worktree, as the lab rules require.
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 harness/bench.py run specs/e11_surface.toml --machine "$(hostname)"
