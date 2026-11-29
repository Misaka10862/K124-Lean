#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 2 || $# -gt 3 ]]; then
  echo 'usage: bash verify.sh REPLAY_ROOT BUILD_DIRECTORY [PARALLEL_JOBS]' >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
replay=$(cd "$1" && pwd)
mkdir -p "$2"
build=$(cd "$2" && pwd)
jobs=${3:-4}
lean=${LEAN_BIN:-lean}

python3 - "$replay" "$here/../../../evidence/replay-comparison.json" <<'PY'
from hashlib import file_digest
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
manifest = json.loads(Path(sys.argv[2]).read_text())["file_hash_checks"]
for name in ("gaussian62/E.txt", "gaussian62/B3.txt", "e62/reduced_candidate.txt",
             "gaussian62/A3_residue.txt"):
    with (root / name).open("rb") as f:
        checksum = file_digest(f, "sha256").hexdigest()
    if checksum != manifest[name]["sha256"]:
        raise SystemExit(f"wrong verified input: {name}")
PY

g++ -std=c++17 -O3 -fopenmp "$here/export_gaussian_lu.cpp" -lgmpxx -lgmp -o "$build/export_gaussian_lu"
"$build/export_gaussian_lu" "$replay/gaussian62/E.txt" "$replay/gaussian62/B3.txt" \
  "$replay/e62/reduced_candidate.txt" "$replay/gaussian62/A3_residue.txt" "$build/witness" "$jobs"
python3 "$here/generate_gaussian_pair.py" --replay "$replay" --witness "$build/witness" --output "$build"

cd "$build"
export LEAN_PATH="$build:$here/..:$here/../../build:${LEAN_PATH:-}"
export K124_LEAN_EXECUTABLE="$lean"
export LEAN_NUM_THREADS=1
for name in GaussianPairEvaluationText GaussianPairActionText GaussianPairLowerText \
  GaussianPairUpperText GaussianPairData
do
  "$lean" -DwarningAsError=true -o "$name.olean" "$name.lean"
done
seq -w 0 30 | xargs -P "$jobs" -I ROW bash -c \
  '"$K124_LEAN_EXECUTABLE" -DwarningAsError=true -o "GaussianPairRows$1.olean" "GaussianPairRows$1.lean"' _ ROW
"$lean" -DwarningAsError=true -o GaussianPairCertificate.olean GaussianPairCertificate.lean
