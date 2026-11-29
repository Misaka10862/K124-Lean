#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

LEAN_BIN=${LEAN_BIN:-lean}
build_dir="$PWD/build"
mkdir -p "$build_dir"
export LEAN_PATH="$build_dir"

"$LEAN_BIN" --version
"$LEAN_BIN" -DwarningAsError=true -o "$build_dir/CertificateData.olean" CertificateData.lean
"$LEAN_BIN" -DwarningAsError=true -o "$build_dir/FiniteCertificate.olean" FiniteCertificate.lean
"$LEAN_BIN" -DwarningAsError=true -o "$build_dir/DetectionBridge.olean" DetectionBridge.lean
