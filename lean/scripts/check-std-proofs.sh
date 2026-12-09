#!/usr/bin/env bash
# Check std's proofs at the solcore-rs commit in scripts/std-proofs.commit against this tree.
#
# Usage: SOLCORE_RS=<solcore-rs checkout> scripts/check-std-proofs.sh [solcore]
#
# Build this tree first (`lake build`). The check runs that commit's scripts/check-proofs.sh,
# without --pinned, with SOLCORE_LEAN set to this checkout: std's proofs, the std-laws tests and
# the ERC20 examples. It takes about 9 minutes after the first compiler build.
#
# SOLCORE_RS is a local solcore-rs checkout whose object store holds the commit; no network is
# used. The commit is exported with `git archive` under TMPDIR. Its compiler is built once,
# offline, with the release's profile, into .upstream/std-proofs/<commit>/solcore. A compiler
# given as the argument is used instead, and then nothing is built.
#
# A change here that breaks std's proofs goes in two steps. It lands here first; a solcore-rs
# commit adapts std/proofs and names it in std/proofs/solcore-lean.commit. Then a commit here
# moves scripts/std-proofs.commit to that solcore-rs commit.
set -euo pipefail

usage='Usage: SOLCORE_RS=<solcore-rs checkout> scripts/check-std-proofs.sh [solcore]'
[[ $# -le 1 && ${1:-} != -* ]] || { echo "$usage" >&2; exit 1; }
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
commit=$(tr -d '[:space:]' < "$root/scripts/std-proofs.commit")
[[ $commit =~ ^[0-9a-f]{40}$ ]] ||
    { echo 'scripts/std-proofs.commit must hold one full solcore-rs commit' >&2; exit 1; }
[[ -n ${SOLCORE_RS:-} ]] ||
    { echo "Set SOLCORE_RS to a local solcore-rs checkout that holds $commit" >&2; exit 1; }
git -C "$SOLCORE_RS" cat-file -e "$commit^{commit}" 2>/dev/null ||
    { echo "$SOLCORE_RS lacks solcore-rs commit $commit: fetch it there first" >&2; exit 1; }

work=$(mktemp -d "${TMPDIR:-/tmp}/check-std-proofs.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
source=$work/solcore-rs
mkdir "$source"
git -C "$SOLCORE_RS" archive "$commit" | tar -xf - -C "$source"

cache=$root/.upstream/std-proofs/$commit
if [[ $# -eq 1 ]]; then
    compiler=$1
elif [[ -x $cache/solcore ]]; then
    compiler=$cache/solcore
else
    echo "Building solcore at $commit into $cache"
    host=$(cd -- "$source" && rustc -vV | awk '/^host: / { print $2 }')
    (cd -- "$source" && CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$cache/target" \
        cargo build --release --locked --target "$host" -p solcore-driver)
    cp "$cache/target/$host/release/solcore" "$cache/solcore.part"
    mv "$cache/solcore.part" "$cache/solcore"
    # Keep only the binary: the cache belongs to one commit, so its build folder is not reused.
    echo "solcore built; its build folder ($(du -sh "$cache/target" | cut -f1)) is removed"
    rm -rf -- "$cache/target"
    compiler=$cache/solcore
fi

echo "Checking std's proofs of solcore-rs $commit with $compiler"
status=0
SOLCORE_LEAN=$root bash "$source/scripts/check-proofs.sh" "$compiler" || status=$?
exit "$status"
