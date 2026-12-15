#!/usr/bin/env bash
# Usage: SOLCORE=<compiler> [SOLCORE_RS=<solcore-rs checkout>] scripts/check-prepared.sh
# Without SOLCORE_RS, the checkout is the directory two levels above SOLCORE's directory.
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=${SOLCORE:-}
compiler=$(command -v -- "$compiler") || { echo "Set SOLCORE to the built solcore binary" >&2; exit 1; }
SOLCORE=$(cd -- "$(dirname -- "$compiler")" && pwd)/$(basename -- "$compiler")
export SOLCORE LAKE_NO_CACHE=true

cd -- "$root"
lake build --wfail Solcore.Frontend.Prepared
python3 Tests/Prepared/compare.py
