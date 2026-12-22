#!/usr/bin/env bash
# Sourced at the top of every job (jobs/*.sbatch and jobs/local/*.sh). Freezes the code the job runs, enters it,
# prints the context every number depends on (commit, machine, CPUs, GPU), and offers require_clean / require_quiet.
set -euo pipefail
EXP="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$EXP"
export LAB_MACHINE="${LAB_MACHINE:-$(hostname -s)}" LAB_DATA="${LAB_DATA:-$HOME/lab-data/$(basename "$EXP")}"
mkdir -p "results/$LAB_MACHINE" "$LAB_DATA"

# Code freeze: the machine agent pulls new commits every 5 minutes, so a job that read its scripts from the live clone
# could start with one version of the code and finish with another. The job therefore runs from its own copy of one
# commit (a git worktree in $LAB_DATA/wt): the commit named in the request (LAB_COMMIT) or the current one. Results
# still land in the main clone, because results/ in the copy is a link to it. The copy is removed when the job ends.
freeze_code() {
  [ "${LAB_FROZEN:-0}" = 1 ] && return 0
  [ "${LAB_FREEZE:-1}" = 1 ] || { echo "== code NOT frozen (LAB_FREEZE=0)"; return 0; }
  local id="${SLURM_JOB_ID:-${LAB_RUN_ID:-$$}}" want="${LAB_COMMIT:-HEAD}" wt
  wt="$LAB_DATA/wt/$id"
  git -C "$EXP" cat-file -e "$want^{commit}" 2>/dev/null || { echo "commit $want is not on this machine yet: the agent pulls every 5 minutes, retry later"; exit 75; }
  git -C "$EXP" worktree prune 2>/dev/null || true
  [ -e "$wt" ] && git -C "$EXP" worktree remove --force "$wt" >/dev/null 2>&1
  git -C "$EXP" worktree add -q --detach "$wt" "$want" || { echo "could not freeze the code (git worktree add)"; exit 4; }
  [ -f "$wt/.git" ] && rm -rf "$wt/results" && ln -s "$EXP/results" "$wt/results"
  # Installed packages are not in the repository, so a frozen copy has none. Point the copy at the clone's
  # node_modules, the way results/ is pointed back: the code is still the frozen commit, only the dependencies are
  # shared. Their versions are pinned by the committed package-lock.json.
  [ -d "$EXP/harness/evm/node_modules" ] && [ ! -e "$wt/harness/evm/node_modules" ] \
    && ln -s "$EXP/harness/evm/node_modules" "$wt/harness/evm/node_modules"
  export LAB_FROZEN=1 LAB_MAIN="$EXP" LAB_WORKTREE="$wt" LAB_RESULTS="$EXP/results"
  trap 'cd "$LAB_MAIN" && git worktree remove --force "$LAB_WORKTREE" >/dev/null 2>&1 || true' EXIT
  EXP="$wt"
  cd "$wt"
}
freeze_code

echo "== job ${SLURM_JOB_ID:-${LAB_RUN_ID:-manual}} on $(hostname) ($LAB_MACHINE) at $(date -Is)"
echo "== commit $(git rev-parse HEAD 2>/dev/null) $(git diff --quiet HEAD -- . ':!results' ':!ops' 2>/dev/null && echo clean || echo DIRTY)${LAB_WORKTREE:+ (frozen copy $LAB_WORKTREE)}"
echo "== cpus allowed: $(python3 -c 'import os; print(len(os.sched_getaffinity(0)))' 2>/dev/null || nproc)  load: $(cut -d' ' -f1-3 /proc/loadavg)"
command -v nvidia-smi >/dev/null && nvidia-smi --query-gpu=name,driver_version,memory.used,temperature.gpu --format=csv,noheader || true

# Measured runs must use committed code, so every number traces back to one commit.
require_clean() {
  git diff --quiet HEAD -- . ':!results' ':!ops' || { echo "code differs from the commit: push the change first"; exit 4; }
}

# Measured runs need the machine to themselves. In Slurm, request the whole node or GPU; locally, exit 75 puts the run
# back in the queue until the machine is quiet.
require_quiet() {
  local load; load=$(cut -d' ' -f1 /proc/loadavg)
  awk -v l="$load" -v m="${LAB_MAX_LOAD:-1.5}" 'BEGIN{exit !(l < m)}' || { echo "machine busy (load $load): retry later"; exit 75; }
}
