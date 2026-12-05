#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LAKE_NO_CACHE=true PYTHONDONTWRITEBYTECODE=1
export SOLCORE=${SOLCORE:-/Users/y_nak/github.com/Y-Nak/solcore-lean/.upstream/prove-poc-20261204/wt/rs/target/debug/solcore}
lake build --wfail sail-runtime
exec python3 scripts/evaluator/compare.py "$@"
