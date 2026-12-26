#!/usr/bin/env bash
# Local reproduction only. Leave the submission JSON unchanged.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
config=$(mktemp "$PWD/.lake/local.XXXXXXXX.json")
trap 'unlink "$config"' EXIT
python3 -B - "$config" "$CON_RON" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

target, checker = map(Path, sys.argv[1:])
if hashlib.sha256(checker.read_bytes()).hexdigest() != (
    "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
):
    raise SystemExit("Unexpected con-ron binary")
c = json.loads(Path("comparator.json").read_text())
if set(c) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}:
    raise SystemExit("Unexpected submission fields")
if c["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
    raise SystemExit("Unexpected axiom policy")
c["external_kernels"] = {"con-ron": [str(checker), "--jobs=2", "--verified"]}
target.write_text(json.dumps(c))
print("VM-only external kernel configuration", c["external_kernels"], flush=True)
PY
# Keep Lake's transient exports in this project. In the bwrap child the
# containing home is masked, then the specific files are bound read-only.
export TMPDIR="$PWD/.lake"
# A single hour for *all* exports and replays, including con-ron.
timeout --kill-after=30s 3600s lake comparator --config "$config"
