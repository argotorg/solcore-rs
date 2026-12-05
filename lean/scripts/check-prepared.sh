#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=${SOLCORE:-/Users/y_nak/github.com/Y-Nak/solcore-lean/.upstream/prove-poc-20261204/wt/rs/target/debug/solcore}
compiler=$(command -v -- "$compiler") || { echo "Set SOLCORE to the built solcore binary" >&2; exit 1; }
SOLCORE=$(cd -- "$(dirname -- "$compiler")" && pwd)/$(basename -- "$compiler")
export SOLCORE LAKE_NO_CACHE=true

cd -- "$root"
lake build --wfail Solcore.Frontend.Prepared
python3 Tests/Prepared/compare.py
