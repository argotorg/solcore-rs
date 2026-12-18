#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
SOLCORE_RS=$(cd -- "${SOLCORE_RS:-$root/..}" && pwd -P)
compiler=${SOLCORE:-$SOLCORE_RS/target/debug/solcore}
compiler=$(command -v -- "$compiler") || { echo "Build target/debug/solcore or set SOLCORE" >&2; exit 1; }
SOLCORE=$(cd -- "$(dirname -- "$compiler")" && pwd -P)/$(basename -- "$compiler")
export SOLCORE SOLCORE_RS LAKE_NO_CACHE=true PYTHONDONTWRITEBYTECODE=1
cd -- "$root"
lake build --wfail sail-runtime
exec python3 scripts/evaluator/compare.py "$@"
