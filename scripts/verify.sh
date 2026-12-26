#!/usr/bin/env bash
# Run from the dedicated Linux checkout after the pinned dependency restore.
# One pass. Lake owns the full build DAG. No second serial build for timing.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
JOBS=${VERIFY_JOBS:-4}
[[ $JOBS =~ ^[1-4]$ ]] || { echo "VERIFY_JOBS must be 1..4" >&2; exit 2; }
start=$SECONDS
run=$(mktemp -d "$PWD/.lake/verify.XXXXXXXX")
echo "Local verification $(date -u +%FT%TZ) workspace=$run"
echo "JOBS=$JOBS LEAN_NUM_THREADS=$LEAN_NUM_THREADS LEAN_IMPORT_WORKERS=$LEAN_IMPORT_WORKERS OMP_NUM_THREADS=$OMP_NUM_THREADS OPENBLAS_NUM_THREADS=$OPENBLAS_NUM_THREADS MKL_NUM_THREADS=$MKL_NUM_THREADS PYTHONHASHSEED=$PYTHONHASHSEED"
/opt/palomar/bin/bwrap --version
sha256sum /opt/palomar/bin/bwrap
if [[ -d .lake/build/lib/lean/Holsm ]]; then
  echo "Using existing project build products"
else
  echo "Fresh project build, dependency cache restored"
fi

# Independent work alongside the single-threaded Lake scheduler. Keep
# diagnostics separate, and emit them in a fixed order even on failure.
pids=()
failed=0
finish_one() {
  if ! wait "${pids[0]}"; then failed=1; fi
  pids=("${pids[@]:1}")
}
launch() {
  if (( ${#pids[@]} >= JOBS )); then finish_one; fi
  local name=$1
  shift
  python3 -Bu scripts/measure.py "$name" "$@" >"$run/$name.log" 2>&1 &
  pids+=("$!")
}
launch build lake build Solution Challenge
launch sources python3 -Bu scripts/audit.py sources
launch dependencies python3 -Bu scripts/audit.py dependencies
launch finite python3 -Bu scripts/finite.py
while (( ${#pids[@]} )); do finish_one; done
cat "$run/sources.log" "$run/dependencies.log" "$run/finite.log"
if ((failed)) || grep -E '^(error|warning):|^.* (error|warning): ' "$run/build.log"; then
  tail -80 "$run/build.log"
  exit 1
fi
tail -6 "$run/build.log"
sha256sum "$run/build.log"

python3 -Bu scripts/measure.py axioms bash -c \
  'lake env lean -j1 -DautoImplicit=false Axioms.lean > "$1"' _ "$run/axioms.log" || {
    cat "$run/axioms.log"
    exit 1
  }
cat "$run/axioms.log"
python3 -Bu scripts/audit.py axioms "$run/axioms.log"
python3 -Bu scripts/measure.py comparator bash scripts/compare.sh 2>&1 | tee "$run/comparator.log"
for result in "con-ron kernel accepts the solution" "Lean default kernel accepts the solution" \
              "Your solution is okay!"; do
  grep -Fxq "$result" "$run/comparator.log" || { echo "Missing $result" >&2; exit 1; }
done
echo "Local verification passed $(date -u +%FT%TZ) total_seconds=$((SECONDS-start))"
