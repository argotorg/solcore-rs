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
    # SAIL documents are not Lake inputs, so give each failure a fresh project build.
    rm -rf -- "$proofs/.lake/build"
    cp "$fixture/.solcore/Sol/"{Std.lean,Main.lean,std.sail.json,main.sail.json} "$generated/"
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

# An unadmitted body still builds and imports. Replay the diagnosis from the
# compiled module, including when the matching source lives at a different root.
cp "$fixture/Admission.lean" "$proofs/"
mkdir "$scratch/src"
cp "$fixture/../src/main.sol" "$scratch/src/"
report='Planted has no fault catalog: main:main.MiniERC20.approve, occurrence 0: binderOK failed on an initialized let (a quantified variable is absent from its type)'
located="$report (main.sol:85:13, source statement 1 of MiniERC20.approve)"
(
    cd "$proofs"
    lake env lean -o .lake/build/lib/lean/Admission.olean Admission.lean
) 2>&1 | tee "$scratch/admission.log"
grep -Fq "warning: $located" "$scratch/admission.log"
mv "$scratch/src" "$scratch/sources"
(
    cd "$proofs"
    lake env lean --stdin <<'LEAN'
import Admission
example : Sol.Std.program.Extends Planted.program := Planted.extends
#solcore_admission Planted
#solcore_admission Planted from "../sources"
LEAN
) 2>&1 | tee "$scratch/import.log"
grep -Fxq "$report (main.sol, source statement 1 of MiniERC20.approve)" "$scratch/import.log"
grep -Fxq "$located" "$scratch/import.log"

std_hash=$(sed -n 's/^solcore_check_std hash "\([0-9a-f]\{64\}\)"$/\1/p' "$generated/Std.lean")
test -n "$std_hash"
wrong_hash=0000000000000000000000000000000000000000000000000000000000000000
regenerate='Rerun `solcore prove` to regenerate the document and its loader, including the dependency import.'

reset_build
sed "s/$std_hash/$wrong_hash/" "$fixture/.solcore/Sol/Std.lean" >"$generated/Std.lean"
sed "s/^ \"hash\": \"$std_hash\"/ \"hash\": \"$wrong_hash\"/" \
    "$fixture/.solcore/Sol/std.sail.json" >"$generated/std.sail.json"
expect_failure 'mismatched std' "The project's std hash is $wrong_hash" \
    "std with hash $std_hash" 'Use a compiler std that matches this solcore-lean checkout'

reset_build
sed "s/^ \"hash\": \"[0-9a-f]*\"/ \"hash\": \"$wrong_hash\"/" \
    "$fixture/.solcore/Sol/main.sail.json" >"$generated/main.sail.json"
expect_failure 'mismatched main document' "the document's hash is $wrong_hash" "$regenerate"

reset_build
sed '/^import Sol\.Std$/d' "$fixture/.solcore/Sol/Main.lean" >"$generated/Main.lean"
expect_failure 'missing dependency import' \
    'it depends on library std, which is not loaded' "$regenerate"
