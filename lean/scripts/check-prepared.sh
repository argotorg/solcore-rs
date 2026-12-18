#!/usr/bin/env bash
# SOLCORE_RS defaults to the parent of lean/. Override its debug binary with SOLCORE.
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
SOLCORE_RS=$(cd -- "${SOLCORE_RS:-$root/..}" && pwd -P)
export SOLCORE_RS
compiler=${SOLCORE:-$SOLCORE_RS/target/debug/solcore}
compiler=$(command -v -- "$compiler") || { echo "Set SOLCORE to the built solcore binary" >&2; exit 1; }
SOLCORE=$(cd -- "$(dirname -- "$compiler")" && pwd)/$(basename -- "$compiler")
export SOLCORE LAKE_NO_CACHE=true

cd -- "$root"
lake build --wfail Solcore.Frontend.Prepared
python3 Tests/Prepared/compare.py
