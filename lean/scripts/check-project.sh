#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
fixture="$root/Tests/Project/proofs"
# A sibling of Project has the same relative path to the solcore-lean checkout.
scratch=$(mktemp -d "$root/Tests/.check-project.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
proofs="$scratch/proofs"
generated="$proofs/.solcore/Sol"
mkdir -p "$generated"
cp "$fixture"/{lakefile.toml,lean-toolchain,Main.lean} "$proofs/"

reset_build() {
    # K documents are not Lake inputs, so give each failure a fresh project build.
    rm -rf -- "$proofs/.lake/build"
    cp "$fixture/.solcore/Sol/"{Std.lean,Main.lean,std.k.json,main.k.json} "$generated/"
}

build() {
    (cd "$proofs" && lake --no-cache --no-ansi build)
}

expect_failure() {
    local label=$1
    shift
    local log="$scratch/build.log"
    if build >"$log" 2>&1; then
        cat "$log" >&2
        printf '%s unexpectedly built\n' "$label" >&2
        exit 1
    fi
    local expected
    for expected in "$@"; do
        if ! grep -Fq -- "$expected" "$log"; then
            cat "$log" >&2
            printf '%s did not report %s\n' "$label" "$expected" >&2
            exit 1
        fi
    done
    printf '%s failed as expected\n' "$label"
}

reset_build
build
for module in Sol/Std Sol/Main Main; do
    test -f "$proofs/.lake/build/lib/lean/$module.olean"
done

std_hash=$(sed -n 's/^solcore_check_std hash "\([0-9a-f]\{64\}\)"$/\1/p' "$generated/Std.lean")
test -n "$std_hash"
wrong_hash=0000000000000000000000000000000000000000000000000000000000000000
regenerate='Rerun `solcore prove` to regenerate the document and its loader, including the dependency import.'

reset_build
sed "s/$std_hash/$wrong_hash/" "$fixture/.solcore/Sol/Std.lean" >"$generated/Std.lean"
sed "s/^ \"hash\": \"$std_hash\"/ \"hash\": \"$wrong_hash\"/" \
    "$fixture/.solcore/Sol/std.k.json" >"$generated/std.k.json"
expect_failure 'mismatched std' "The project's std hash is $wrong_hash" \
    "std with hash $std_hash" 'Use a compiler std that matches this solcore-lean checkout'

reset_build
sed "s/^ \"hash\": \"[0-9a-f]*\"/ \"hash\": \"$wrong_hash\"/" \
    "$fixture/.solcore/Sol/main.k.json" >"$generated/main.k.json"
expect_failure 'mismatched main document' "the document's hash is $wrong_hash" "$regenerate"

reset_build
sed '/^import Sol\.Std$/d' "$fixture/.solcore/Sol/Main.lean" >"$generated/Main.lean"
expect_failure 'missing dependency import' \
    'it depends on library std, which is not loaded' "$regenerate"
