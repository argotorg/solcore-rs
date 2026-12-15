#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LAKE_NO_CACHE=true PYTHONDONTWRITEBYTECODE=1
[[ -n ${SOLCORE:-} ]] || { echo "Set SOLCORE to the built solcore binary" >&2; exit 1; }
export SOLCORE
lake build --wfail sail-runtime
exec python3 scripts/evaluator/compare.py "$@"
