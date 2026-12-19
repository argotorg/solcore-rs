#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
compiler=${SOLCORE:-$root/../target/debug/solcore}
compiler=$(command -v -- "$compiler") || { echo "Build target/debug/solcore or set SOLCORE" >&2; exit 1; }
SOLCORE=$(cd -- "$(dirname -- "$compiler")" && pwd -P)/$(basename -- "$compiler")
export SOLCORE LAKE_NO_CACHE=true PYTHONDONTWRITEBYTECODE=1
cd -- "$root"
lake build --wfail sail-runtime
exec python3 scripts/evaluator/compare.py "$@"
