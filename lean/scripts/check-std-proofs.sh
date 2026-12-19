#!/usr/bin/env bash
# Build lean/ and the Rust compiler first. Forward --clean and the optional compiler path.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
exec bash "$root/scripts/check-proofs.sh" "$@"
