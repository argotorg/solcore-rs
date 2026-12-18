#!/usr/bin/env bash
# Build lean/ and the compiler first. Forward --clean and the optional compiler.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
exec bash "$root/scripts/check-proofs.sh" "$@"
