#!/bin/bash
# Sourced by verify.sh and compare.sh in the package root.
[[ $(uname -s) == Linux ]] || { echo "Use the Linux verification host" >&2; exit 2; }
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export GIT_OPTIONAL_LOCKS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
export PALOMAR=/opt/palomar/PalomarSubmission CON_RON=/opt/palomar/bin/con-ron
export COMPARATOR_BWRAP="$PWD/scripts/bwrap-threads.sh"
unset LEAN_PATH LEAN_SRC_PATH
[[ -x $CON_RON && -x /opt/palomar/bin/bwrap && -x $COMPARATOR_BWRAP ]]
[[ -f .lake/packages/mathlib/Mathlib.lean ]] || {
  echo "Prepare the pinned dependencies before verification" >&2
  exit 2
}
