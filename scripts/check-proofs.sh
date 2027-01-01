#!/usr/bin/env bash
# Check std's proofs, the std-laws, entry-codecs, playground-token, playground-derived,
# playground-bonus-done, playground-bonus, playground-demo-hooks, playground-vaults, playground-reentrancy,
# playground-extensions and playground-mini-nft tests, the two ERC20 example projects, the tutorial's
# example project, the outcomes and std-e2e tests and the typed-calls test from clean copies. Check a
# project from `solcore new`. Each body of std must have a law in std's proofs or be listed in
# `scripts/std-coverage.txt`.
#
# Usage: scripts/check-proofs.sh [--clean] [solcore]
# Use this tree's std and Lean library. --clean requires a clean worktree.
set -euo pipefail

usage='Usage: scripts/check-proofs.sh [--clean] [solcore]'
clean=false
if [[ ${1:-} == --clean ]]; then clean=true; shift; fi
[[ $# -le 1 && ${1:-} != -* ]] || { echo "$usage" >&2; exit 1; }
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
if $clean; then
    [[ $(git -C "$root" rev-parse --show-toplevel) == "$root" ]] ||
        { echo "--clean requires the repository root" >&2; exit 1; }
    changes=$(git --no-optional-locks -C "$root" status --porcelain --untracked-files=normal)
    [[ -z $changes ]] || { echo "--clean requires a clean checkout" >&2; echo "$changes" >&2; exit 1; }
fi
compiler=${1:-${SOLCORE:-$root/target/debug/solcore}}
compiler=$(command -v -- "$compiler") || {
    echo "Pass the built solcore binary as the argument or set SOLCORE" >&2; exit 1; }
compiler=$(cd -- "$(dirname -- "$compiler")" && pwd)/$(basename -- "$compiler")
export LAKE_NO_CACHE=true
unset SOLCORE_STD SOLCORE_LEAN
[[ -f $root/lean/lakefile.lean ]] || { echo "Missing $root/lean/lakefile.lean" >&2; exit 1; }
cmp "$root/lean/lean-toolchain" "$root/std/proofs/lean-toolchain"

work=$(mktemp -d "${TMPDIR:-/tmp}/check-proofs.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
# The driver looks for the Lean library beside the staged std.
ln -s "$root/lean" "$work/lean"
std_root="$work/std"
std_generated="$std_root/proofs/.solcore/SolStd"

unexpected() { cat "$log" >&2; echo "$*" >&2; exit 1; }

# Copy a directory without Lake's and the driver's output.
export_clean() {
    mkdir -p "$2"
    (cd "$1" && tar --exclude './proofs/.lake' --exclude './proofs/.solcore' \
        --exclude './proofs/lake-manifest.json' -cf - .) | (cd "$2" && tar -xf -)
}

# Seed a project's copy of std's proofs with std's own build: Lake rebuilds only what its traces reject.
seed_copy() {
    mkdir -p "$1/.lake"
    cp -cR "$std_root/proofs/.lake/build" "$1/.lake/build" 2>/dev/null ||
        cp -R "$std_root/proofs/.lake/build" "$1/.lake/build"
}

# Direct Lake calls in staged projects need the same path the driver supplies.
project_lake() { SOLCORE_LEAN="$root/lean" lake "$@"; }

check_std() (
    echo 'Checking std/proofs'
    export_clean "$root/std" "$std_root"
    log="$work/std.log"
    TIMEFORMAT='clean solcore prove in std/proofs: %3R s'
    time { (cd "$std_root/proofs" && "$compiler" prove) >"$log" 2>&1 || unexpected "std's proofs failed"; }
    test -s "$std_generated/Std.lean"
    test -s "$std_generated/std.sail.json"
    test -s "$std_root/proofs/.lake/build/lib/lean/SolStd/Std.olean"
    echo "std's loader written and std's proofs built"
    # Each body of std has a law, or is listed in scripts/std-coverage.txt.
    (cd "$std_root/proofs" && project_lake env lean "$root/scripts/std-coverage.lean") >"$work/std-laws.json" 2>"$log" ||
        unexpected "std's coverage did not run"
    log="$work/std-coverage.log"
    python3 "$root/scripts/std-coverage.py" "$work/std-laws.json" "$std_generated/std.sail.json" \
        "$root/scripts/std-coverage.txt" >"$log" 2>&1 || unexpected "scripts/std-coverage.txt differs from std's proofs"
    tail -1 "$log"
)

prove() { (cd "$scratch" && "$compiler" prove --std-root "$std_root") >"$log" 2>&1; }

check_theorems() {
    local -a results theorems
    results=(approve_returns mint_returns transferFrom_holder transferFrom_allowed transferFrom_insufficient)
    theorems=("${results[@]}" approve_every mint_every transferFrom_holder_every transferFrom_allowed_every transferFrom_insufficient_every)
    if [[ $1 == erc20-public ]]; then
        theorems+=(ERC20.fallback_zero ERC20.nonpayable ERC20.run_head_complete
            ERC20.mint_truncated ERC20.approve_truncated ERC20.transferFrom_truncated
            ERC20.approve_dirty ERC20.transferFrom_dirty
            approve_entry mint_entry transferFrom_holder_entry transferFrom_allowed_entry transferFrom_insufficient_entry run_entry)
    fi
    {
        echo 'import Main'
        if [[ $1 == erc20-public ]]; then printf '%s\n' 'import Main.EntryGuards' 'import Main.Runtime'; fi
        printf '#print axioms MiniERC20.%s\n' "${theorems[@]}"
    } | (cd "$proofs" && project_lake env lean --stdin) > "$scratch/axioms" || { cat "$scratch/axioms" >&2; exit 1; }
    python3 - "$scratch/axioms" "${theorems[@]}" <<'PY'
import re, sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in sys.argv[2:]:
    head = re.escape("'MiniERC20." + name + "'")
    rows = re.findall("^" + head + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", report, re.M)
    if len(rows) != 1:
        sys.exit(f"missing or ambiguous axiom report for {name}\n{report}")
    used = {s.strip() for s in rows[0].split(",") if s.strip()}
    if used - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(used - allowed)}")
print(f"{len(sys.argv) - 2} theorem axiom lists checked: propext, Classical.choice, Quot.sound only")
PY

    # Compare the complete binder telescope and result of each entry theorem to its
    # method theorem specialized at the loaded program.
    (cd "$proofs" && project_lake env lean --stdin) <<'LEAN'
import Main
open Lean Meta Elab Command Solcore Solcore.Prove

elab "check_entry_statement " method:ident every:ident : command => liftTermElabM do
  let methodTerm := mkConst (← realizeGlobalConstNoOverloadWithInfo method)
  let everyTerm := mkConst (← realizeGlobalConstNoOverloadWithInfo every)
  let program := mkConst ``Sol.Main.program
  let atMain := mkApp2 methodTerm program (mkApp (mkConst ``SourceSemantics.Program.Extends.refl) program)
  let expected ← forallTelescope (← inferType atMain) fun args result => do
    let head ← if result.isAppOf ``Returns then pure ``EntryReturns
      else if result.isAppOf ``Reverts then pure ``EntryRevertsExact
      else throwError "unexpected method conclusion {result}"
    mkForallFVars args (mkAppN (mkConst head) result.getAppArgs)
  unless ← isDefEq (← inferType everyTerm) expected do
    throwErrorAt every "entry statement differs from the specialized method statement"

check_entry_statement MiniERC20.approve_returns MiniERC20.approve_every
check_entry_statement MiniERC20.mint_returns MiniERC20.mint_every
check_entry_statement MiniERC20.transferFrom_holder MiniERC20.transferFrom_holder_every
check_entry_statement MiniERC20.transferFrom_allowed MiniERC20.transferFrom_allowed_every
check_entry_statement MiniERC20.transferFrom_insufficient MiniERC20.transferFrom_insufficient_every
LEAN
    echo 'five entry statements match the method hypotheses and outcomes'
}

check_runtime_entries() {
    local check="$root/scripts/check-runtime-entries.lean"
    (cd "$proofs" && project_lake env lean "$check")
    echo 'six runtime entry statements match their method hypotheses, ABI, and final states'

    # Change only the externally observed bool in the handwritten approve theorem.
    python3 - "$check" "$proofs/PlantedEntry.lean" <<'PYPLANT'
from pathlib import Path
import sys
text = Path(sys.argv[1]).read_text()
old = "(Evm.wordBytes (flagWord true))"
assert text.count(old) == 1
Path(sys.argv[2]).write_text(text.replace(old, "(Evm.wordBytes (flagWord false))"))
PYPLANT
    if (cd "$proofs" && project_lake env lean PlantedEntry.lean) > "$log" 2>&1; then
        unexpected 'approve with false output unexpectedly built'
    fi
    grep -Eq '^PlantedEntry.lean:[0-9]+:[0-9]+: error: .*runtime entry statement' "$log" ||
        unexpected 'approve output plant did not fail at the dispatch tactic'
    echo 'public approve output plant rejected at solcore_entry_apply'
}

# Make one edit to a clean input, then require a Lean error inside the named
# public theorem. A frontend error, a stale import or an unrelated failure fails the check.
plant() {
    local kind=$1 name=$2 module=$3 old=$4 new=$5
    local file="Main/$module.lean" input location
    cp "$project/src/main.sol" "$scratch/src/main.sol"
    cp "$project/proofs/Main/"*.lean "$proofs/Main/"
    if [[ $kind == source ]]; then input=src/main.sol; else input=proofs/$file; fi
    location=$(python3 - "$scratch/$input" "$kind" "$name" "$old" "$new" <<'PY'
import re, sys
from pathlib import Path

path, kind, name, old, new = sys.argv[1:]
f = Path(path)
text = f.read_text()
start, end = 0, len(text)
if kind == "statement":
    match = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M)
    if not match:
        sys.exit(f"missing theorem {name}")
    start, end = match.start(), text.index(" := by", match.end())
part = text[start:end]
if part.count(old) != 1 or old == new:
    sys.exit(f"{f.name}: expected one distinct edit for {name}")
index = start + part.index(old)
first = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
print(text.count("\n", 0, index + first) + 1)
f.write_text(text[:index] + new + text[index + len(old):])
PY
)
    if prove; then unexpected "$kind plant for $name unexpectedly built"; fi
    if [[ $kind == source ]]; then
        cmp -s "$expected/Sol/main.sail.json" "$generated/Sol/main.sail.json" && unexpected 'main document stayed unchanged'
        cmp -s "$expected/Sol/Main.lean" "$generated/Sol/Main.lean" && unexpected 'main import stayed unchanged'
        check_std_copy
    else
        diff -ru --exclude StdProofs "$expected" "$generated"
    fi
    python3 - "$log" "$proofs" "$file" "$name" "$kind" "$input:$location" <<'PY'
import re, sys
from pathlib import Path

log, proofs, file, name, kind, edit = sys.argv[1:]
lines = (Path(proofs) / file).read_text().splitlines()
start = next(i for i, line in enumerate(lines, 1) if re.match(r"^theorem " + re.escape(name) + r"\b", line))
end = next((i for i in range(start + 1, len(lines) + 1) if re.match(r"^\S", lines[i - 1])), len(lines) + 1)
output = Path(log).read_text()
for line in output.splitlines():
    m = re.match(r"^error: (?:.*/)?" + re.escape(file) + r":(\d+):(\d+): (.*)", line)
    if m and start <= int(m[1]) < end and m[3] == "unsolved goals":
        print(f"{kind:9} {edit} -> MiniERC20.{name} at {file}:{m[1]}:{m[2]} ({m[3]})")
        break
else:
    sys.exit(f"{kind} plant did not fail with an unproved goal in {file}'s {name}\n{output}")
PY
}

check_plants() {
    plant source approve_returns Approve 'allowance[msg_sender][usr] = amt;' 'allowance[msg_sender][usr] = uint256(0);'
    plant source mint_returns Mint 'totalSupply = Num.add(totalSupply, amount);' 'totalSupply = totalSupply;'
    plant source transferFrom_holder Transfer $'balances[dst] = balances[dst] + amt;\n        return true;' \
        $'balances[dst] = balances[dst] + amt;\n        return src != msg_sender;'
    plant source transferFrom_allowed Transfer $'            allowance[src][msg_sender] -= amt;' \
        '            allowance[src][msg_sender] -= uint256(0);'
    plant source transferFrom_insufficient Transfer '0x746f6b656e2f696e73756666696369656e742d62616c616e6365' \
        '0x746f6b656e2f696e73756666696369656e742d62616c616e6364'

    plant statement approve_returns Approve '(.bool true)' '(.bool false)'
    plant statement mint_returns Mint '(afterMint s amount)' 's'
    plant statement transferFrom_holder Transfer '(.bool true)' '(.bool false)'
    plant statement transferFrom_allowed Transfer '(afterAllowed s src dst caller amount)' '(afterTransfer s src dst amount)'
    plant statement transferFrom_insufficient Transfer '(Evm.wordBytes insufficientBalance)' '(Evm.wordBytes Word.zero)'
    echo 'all ten plants rejected at their theorems'
}

# The project's copy of std's loader and document is the one std's own run wrote.
check_std_copy() {
    cmp "$std_generated/std.sail.json" "$generated/StdProofs/.solcore/SolStd/std.sail.json"
    cmp "$std_generated/Std.lean" "$generated/StdProofs/.solcore/SolStd/Std.lean"
}

# A main document written against another std fails at its loader's hash check.
check_std_hash_plant() {
    cp "$project/src/main.sol" "$scratch/src/main.sol"
    cp "$project/proofs/Main/"*.lean "$proofs/Main/"
    prove || unexpected 'restored project failed'
    local hash zeros
    hash=$(python3 - "$generated/Sol/main.sail.json" "$std_generated/std.sail.json" <<'PY'
import json, sys
from pathlib import Path

main_path, std_path = map(Path, sys.argv[1:])
std_hash = json.loads(std_path.read_text())["hash"]
text = main_path.read_text()
if text.count(std_hash) != 1:
    sys.exit(f"expected std's hash {std_hash} once in {main_path.name}")
main_path.write_text(text.replace(std_hash, "0" * len(std_hash)))
print(std_hash)
PY
)
    if (cd "$proofs" && project_lake build) > "$log" 2>&1; then
        unexpected 'main document with a planted std hash unexpectedly built'
    fi
    zeros=$(printf '%*s' "${#hash}" '' | tr ' ' 0)
    grep -Fq "main.sail.json: it was written against library std of hash $zeros; the one loaded has hash $hash" "$log" ||
        unexpected 'planted std hash did not fail at the loader'
    echo 'planted std hash rejected at the main loader'
}

# The tests of std's entry commands, over three contracts that are copies of sources kept elsewhere.
check_std_laws() (
    echo 'Checking tests/proofs/std-laws'
    project="$root/tests/proofs/std-laws"
    scratch="$work/std-laws"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/std-laws: %3R s'
    time { prove || unexpected 'std-laws project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/StdProofsTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/StdProofsTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the std-laws project and its $count tests built"
)

# The outcomes solcore_outcomes finds for the tutorial's Vault, with the tutorial's results proved
# from them (one under the contract's premise), and the slot facts solcore_apart gives for the
# ERC20 example (copies of their sources).
check_outcomes() (
    echo 'Checking tests/proofs/outcomes'
    project="$root/tests/proofs/outcomes"
    scratch="$work/outcomes"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/outcomes: %3R s'
    time { prove || unexpected 'outcomes project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/OutcomesTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/OutcomesTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the outcomes project and its $count tests built"
)

# The entry codecs of one-word arguments and results, over four contracts with a method per type,
# and the malformed words std's decoder rejects.
check_entry_codecs() (
    echo 'Checking tests/proofs/entry-codecs'
    project="$root/tests/proofs/entry-codecs"
    scratch="$work/entry-codecs"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/entry-codecs: %3R s'
    time { prove || unexpected 'entry-codecs project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/EntryCodecsTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/EntryCodecsTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the entry-codecs project and its $count tests built"
)

# The method theorems of the playground's workshop token, a copy of its source.
check_playground_token() (
    echo 'Checking tests/proofs/playground-token'
    project="$root/tests/proofs/playground-token"
    scratch="$work/playground-token"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-token: %3R s'
    time { prove || unexpected 'playground-token project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/TokenTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/TokenTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-token project and its $count tests built"
)

# The method theorems of workshop-solution's token and LightSwitch, copies of their sources, over
# their data types' derived storage impls.
check_playground_derived() (
    echo 'Checking tests/proofs/playground-derived'
    project="$root/tests/proofs/playground-derived"
    scratch="$work/playground-derived"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-derived: %3R s'
    time { prove || unexpected 'playground-derived project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/DerivedTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/DerivedTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-derived project and its $count tests built"
)

# The method theorems of workshop-bonus-done's token, a copy of its source, over its stored hook's
# derived storage impls.
check_playground_bonus_done() (
    echo 'Checking tests/proofs/playground-bonus-done'
    project="$root/tests/proofs/playground-bonus-done"
    scratch="$work/playground-bonus-done"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-bonus-done: %3R s'
    time { prove || unexpected 'playground-bonus-done project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/BonusDoneTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/BonusDoneTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-bonus-done project and its $count tests built"
)

# The method theorems of workshop-bonus's token, a copy of its source, over its stored hook's derived
# storage impls.
check_playground_bonus() (
    echo 'Checking tests/proofs/playground-bonus'
    project="$root/tests/proofs/playground-bonus"
    scratch="$work/playground-bonus"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-bonus: %3R s'
    time { prove || unexpected 'playground-bonus project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/BonusTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/BonusTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-bonus project and its $count tests built"
)

# The method theorems of workshop-demo-hooks's token, a copy of its source, over its stored hook's
# derived storage impls.
check_playground_demo_hooks() (
    echo 'Checking tests/proofs/playground-demo-hooks'
    project="$root/tests/proofs/playground-demo-hooks"
    scratch="$work/playground-demo-hooks"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-demo-hooks: %3R s'
    time { prove || unexpected 'playground-demo-hooks project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/DemoHooksTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/DemoHooksTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-demo-hooks project and its $count tests built"
)

# The laws of composition's engine and the method theorems of its vaults, copies of their sources,
# over std's call laws.
check_playground_vaults() (
    echo 'Checking tests/proofs/playground-vaults'
    project="$root/tests/proofs/playground-vaults"
    scratch="$work/playground-vaults"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-vaults: %3R s'
    time { prove || unexpected 'playground-vaults project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/VaultsTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/VaultsTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-vaults project and its $count tests built"
)

# The method theorems of reentrancy's vault, copies of its sources, whose methods pass lambdas to its
# locks, over std's laws of a closure applied through the prelude's invoke.
check_playground_reentrancy() (
    echo 'Checking tests/proofs/playground-reentrancy'
    project="$root/tests/proofs/playground-reentrancy"
    scratch="$work/playground-reentrancy"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-reentrancy: %3R s'
    time { prove || unexpected 'playground-reentrancy project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/ReentrancyTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/ReentrancyTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-reentrancy project and its $count tests built"
)

# The method theorems of extensions' token, copies of its five sources, over its stored data types'
# derived storage impls and the balances' mapping passed by its storage reference.
check_playground_extensions() (
    echo 'Checking tests/proofs/playground-extensions'
    project="$root/tests/proofs/playground-extensions"
    scratch="$work/playground-extensions"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-extensions: %3R s'
    time { prove || unexpected 'playground-extensions project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/ExtensionsTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/ExtensionsTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-extensions project and its $count tests built"
)

# The method theorems of mini-nft's MiniNFT, a copy of its source, over its stored Option<address>
# entries' derived laws.
check_playground_mini_nft() (
    echo 'Checking tests/proofs/playground-mini-nft'
    project="$root/tests/proofs/playground-mini-nft"
    scratch="$work/playground-mini-nft"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/playground-mini-nft: %3R s'
    time { prove || unexpected 'playground-mini-nft project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/MiniNftTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/MiniNftTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the playground-mini-nft project and its $count tests built"
)

# The method theorems of contracts in tests/e2e, copies of their sources, over std's laws.
check_std_e2e() (
    echo 'Checking tests/proofs/std-e2e'
    project="$root/tests/proofs/std-e2e"
    scratch="$work/std-e2e"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/std-e2e: %3R s'
    time { prove || unexpected 'std-e2e project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/E2ETest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/E2ETest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the std-e2e project and its $count tests built"
)

check_template() (
    echo 'Checking solcore new'
    scratch="$work/template"
    proofs="$scratch/proofs"
    generated="$proofs/.solcore"
    log="$work/template.log"

    "$compiler" new "$scratch" >"$log" 2>&1 || unexpected 'solcore new failed'
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in the template: %3R s'
    time { prove || unexpected 'template project failed'; }
    check_std_copy
    test -s "$proofs/.lake/build/lib/lean/Sol/Main.olean"
    test -s "$proofs/.lake/build/lib/lean/Main.olean"
    echo 'the project from solcore new built'
)

check_project() (
    project="$root/examples/$1"
    test_module=$2
    echo "Checking examples/$1"
    scratch="$work/$1"
    proofs="$scratch/proofs"
    expected="$project/proofs/.solcore"
    generated="$proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"

    TIMEFORMAT='clean solcore prove: %3R s'
    time { prove || unexpected 'clean project failed'; }
    diff -ru --exclude StdProofs "$expected" "$generated"
    check_std_copy
    for module in Sol/Main Main Main/Every Main/Regression "Main/$test_module"; do
        test -s "$proofs/.lake/build/lib/lean/$module.olean"
    done
    test -s "$generated/StdProofs/.lake/build/lib/lean/SolStd/Std.olean"
    # Search authored and generated inputs, including hidden files, independently of Lean warnings.
    if grep -rnw --exclude-dir=.lake --exclude-dir=StdProofs -- sorry "$project"; then
        echo 'unfinished proof in the project' >&2; exit 1
    else
        status=$?; [[ $status == 1 ]] || exit "$status"
    fi
    echo 'generated files match and all project proofs built'
    check_theorems "$1"
    if [[ $1 == erc20 ]]; then check_plants; check_std_hash_plant; else check_runtime_entries; fi
)

# The example project of docs/proving.md: the tutorial quotes it exactly, its generated files are
# current, every module builds, and the theorems the tutorial names use only the standard axioms.
check_tutorial() (
    project="$root/examples/tutorial"
    echo 'Checking examples/tutorial'
    python3 "$root/scripts/check-tutorial-excerpts.py" "$root/docs/proving.md" "$project" "$root/std/proofs"
    scratch="$work/tutorial"
    proofs="$scratch/proofs"
    generated="$proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in examples/tutorial: %3R s'
    time { prove || unexpected 'tutorial project failed'; }
    diff -ru --exclude StdProofs "$project/proofs/.solcore" "$generated"
    check_std_copy
    local module
    for module in "$project"/proofs/Vault/*.lean; do
        test -s "$proofs/.lake/build/lib/lean/Vault/$(basename -- "$module" .lean).olean"
    done
    if grep -rnw --exclude-dir=.lake --exclude-dir=StdProofs -- sorry "$project"; then
        echo 'unfinished proof in the tutorial' >&2; exit 1
    else
        status=$?; [[ $status == 1 ]] || exit "$status"
    fi
    local -a theorems=(deposit_returns deposit_overflow deposit_past_cap withdraw_returns withdraw_low
        totalDeposits_returns capped_reachable Step.runs Construct.returns constructed_capped
        capped_after_constructor deposit_entry withdraw_low_entry totalDeposits_entry
        call_keeps_cap capped_after_calls capped_after_constructor_calls)
    {
        echo 'import Vault'
        printf '#print axioms Vault.%s\n' "${theorems[@]}"
    } | (cd "$proofs" && project_lake env lean --stdin) > "$scratch/axioms" || { cat "$scratch/axioms" >&2; exit 1; }
    python3 - "$scratch/axioms" "${theorems[@]}" <<'PY'
import re, sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in sys.argv[2:]:
    head = re.escape("'Vault." + name + "'")
    rows = re.findall("^" + head + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", report, re.M)
    if len(rows) != 1:
        sys.exit(f"missing or ambiguous axiom report for {name}\n{report}")
    used = {s.strip() for s in rows[0].split(",") if s.strip()}
    if used - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(used - allowed)}")
PY
    echo "the tutorial project built and ${#theorems[@]} of its theorems use the standard axioms only"
)

start=$SECONDS
# Neither std's proofs nor the Lean library's tactics may reserve an ordinary word.
python3 "$root/scripts/check-syntax-atoms.py" "$root/std/proofs/StdProofs" "$root/lean/Solcore/Prove/Tactic"
# Both packages elaborate these same proofs against their own generated Sol.Main.
for file in Main.lean Main/{Approve,Calls,Every,Fields,Mint,Regression,State,Transfer}.lean; do
    cmp "$root/examples/erc20/proofs/$file" "$root/examples/erc20-public/proofs/$file"
done
# The std-laws and playground-token projects' contracts are copies, each equal to its source.
cmp "$root/tests/e2e/ownable/main.sol" "$root/tests/proofs/std-laws/src/ownable.sol"
cmp "$root/examples/erc20/src/main.sol" "$root/tests/proofs/std-laws/src/minierc20.sol"
cmp "$root/crates/driver/tests/fixtures/sail/returning/main.sol" "$root/tests/proofs/std-laws/src/returning.sol"
cmp "$root/playground/src/examples/workshop-2-done/Token.sol" "$root/tests/proofs/playground-token/src/Token.sol"
# And the outcomes project's.
cmp "$root/examples/tutorial/src/main.sol" "$root/tests/proofs/outcomes/src/vault.sol"
cmp "$root/examples/erc20/src/main.sol" "$root/tests/proofs/outcomes/src/minierc20.sol"
# So are the playground-derived project's.
cmp "$root/playground/src/examples/workshop-solution/Token.sol" "$root/tests/proofs/playground-derived/src/Token.sol"
cmp "$root/playground/src/examples/workshop-solution/events.sol" "$root/tests/proofs/playground-derived/src/events.sol"
cmp "$root/playground/src/examples/workshop-solution/ownable.sol" "$root/tests/proofs/playground-derived/src/ownable.sol"
cmp "$root/playground/src/examples/trait/LightSwitch.sol" "$root/tests/proofs/playground-derived/src/LightSwitch.sol"
# And the playground-bonus-done project's.
cmp "$root/playground/src/examples/workshop-bonus-done/Token.sol" "$root/tests/proofs/playground-bonus-done/src/Token.sol"
cmp "$root/playground/src/examples/workshop-bonus-done/change.sol" "$root/tests/proofs/playground-bonus-done/src/change.sol"
cmp "$root/playground/src/examples/workshop-bonus-done/events.sol" "$root/tests/proofs/playground-bonus-done/src/events.sol"
cmp "$root/playground/src/examples/workshop-bonus-done/hooks.sol" "$root/tests/proofs/playground-bonus-done/src/hooks.sol"
cmp "$root/playground/src/examples/workshop-bonus-done/ownable.sol" "$root/tests/proofs/playground-bonus-done/src/ownable.sol"
# And the playground-bonus and playground-demo-hooks projects'.
cmp "$root/playground/src/examples/workshop-bonus/Token.sol" "$root/tests/proofs/playground-bonus/src/Token.sol"
cmp "$root/playground/src/examples/workshop-bonus/change.sol" "$root/tests/proofs/playground-bonus/src/change.sol"
cmp "$root/playground/src/examples/workshop-bonus/events.sol" "$root/tests/proofs/playground-bonus/src/events.sol"
cmp "$root/playground/src/examples/workshop-bonus/hooks.sol" "$root/tests/proofs/playground-bonus/src/hooks.sol"
cmp "$root/playground/src/examples/workshop-bonus/ownable.sol" "$root/tests/proofs/playground-bonus/src/ownable.sol"
cmp "$root/playground/src/examples/workshop-demo-hooks/Token.sol" "$root/tests/proofs/playground-demo-hooks/src/Token.sol"
cmp "$root/playground/src/examples/workshop-demo-hooks/change.sol" "$root/tests/proofs/playground-demo-hooks/src/change.sol"
cmp "$root/playground/src/examples/workshop-demo-hooks/events.sol" "$root/tests/proofs/playground-demo-hooks/src/events.sol"
cmp "$root/playground/src/examples/workshop-demo-hooks/hooks.sol" "$root/tests/proofs/playground-demo-hooks/src/hooks.sol"
cmp "$root/playground/src/examples/workshop-demo-hooks/ownable.sol" "$root/tests/proofs/playground-demo-hooks/src/ownable.sol"
# And the playground-vaults project's.
cmp "$root/playground/src/examples/composition/Vaults.sol" "$root/tests/proofs/playground-vaults/src/Vaults.sol"
cmp "$root/playground/src/examples/composition/engine.sol" "$root/tests/proofs/playground-vaults/src/engine.sol"
# And the playground-reentrancy project's.
cmp "$root/playground/src/examples/reentrancy/Vault.sol" "$root/tests/proofs/playground-reentrancy/src/Vault.sol"
cmp "$root/playground/src/examples/reentrancy/reentrancy.sol" "$root/tests/proofs/playground-reentrancy/src/reentrancy.sol"
# And the playground-extensions project's.
cmp "$root/playground/src/examples/extensions/Token.sol" "$root/tests/proofs/playground-extensions/src/Token.sol"
cmp "$root/playground/src/examples/extensions/capped.sol" "$root/tests/proofs/playground-extensions/src/capped.sol"
cmp "$root/playground/src/examples/extensions/erc20core.sol" "$root/tests/proofs/playground-extensions/src/erc20core.sol"
cmp "$root/playground/src/examples/extensions/ownable.sol" "$root/tests/proofs/playground-extensions/src/ownable.sol"
cmp "$root/playground/src/examples/extensions/pausable.sol" "$root/tests/proofs/playground-extensions/src/pausable.sol"
# And the playground-mini-nft project's.
cmp "$root/playground/src/examples/mini-nft/MiniNFT.sol" "$root/tests/proofs/playground-mini-nft/src/MiniNFT.sol"
cmp "$root/playground/src/examples/mini-nft/option.sol" "$root/tests/proofs/playground-mini-nft/src/option.sol"
# And the std-e2e project's, each a copy of a tests/e2e contract.
cmp "$root/tests/e2e/checked-arith/main.sol" "$root/tests/proofs/std-e2e/src/checked_arith.sol"
cmp "$root/tests/e2e/shift-operators/main.sol" "$root/tests/proofs/std-e2e/src/shift_operators.sol"
cmp "$root/tests/e2e/basic/main.sol" "$root/tests/proofs/std-e2e/src/basic.sol"
cmp "$root/tests/e2e/121counter/main.sol" "$root/tests/proofs/std-e2e/src/counter.sol"
cmp "$root/tests/e2e/122counters/main.sol" "$root/tests/proofs/std-e2e/src/counters.sol"
cmp "$root/tests/e2e/123stackAndStorage/main.sol" "$root/tests/proofs/std-e2e/src/stack_and_storage.sol"
cmp "$root/tests/e2e/std-word-correctness/main.sol" "$root/tests/proofs/std-e2e/src/std_word_correctness.sol"
cmp "$root/tests/e2e/unchecked-scope/main.sol" "$root/tests/proofs/std-e2e/src/unchecked_scope.sol"
cmp "$root/tests/e2e/msg-context/main.sol" "$root/tests/proofs/std-e2e/src/msg_context.sol"
cmp "$root/tests/e2e/persistent-storage/main.sol" "$root/tests/proofs/std-e2e/src/persistent_storage.sol"
cmp "$root/tests/e2e/hashes/main.sol" "$root/tests/proofs/std-e2e/src/hashes.sol"
cmp "$root/tests/e2e/ecrecover/main.sol" "$root/tests/proofs/std-e2e/src/ecrecover.sol"
cmp "$root/tests/e2e/eip712/main.sol" "$root/tests/proofs/std-e2e/src/eip712.sol"
cmp "$root/tests/e2e/p256verify/main.sol" "$root/tests/proofs/std-e2e/src/p256verify.sol"
cmp "$root/tests/e2e/revert/main.sol" "$root/tests/proofs/std-e2e/src/revert.sol"
cmp "$root/tests/e2e/revert-raw/main.sol" "$root/tests/proofs/std-e2e/src/revert_raw.sol"
cmp "$root/tests/e2e/payable/main.sol" "$root/tests/proofs/std-e2e/src/payable_e2e.sol"
cmp "$root/tests/e2e/nonpayable-ctor/main.sol" "$root/tests/proofs/std-e2e/src/nonpayable_ctor.sol"
cmp "$root/tests/e2e/fallback/main.sol" "$root/tests/proofs/std-e2e/src/fallback_e2e.sol"
cmp "$root/tests/e2e/ownable/main.sol" "$root/tests/proofs/std-e2e/src/ownable.sol"
cmp "$root/tests/e2e/evm-word-boundaries/main.sol" "$root/tests/proofs/std-e2e/src/evm_word_boundaries.sol"
cmp "$root/tests/e2e/abi-boundaries/main.sol" "$root/tests/proofs/std-e2e/src/abi_boundaries.sol"
cmp "$root/tests/e2e/abi-sum-roundtrip/main.sol" "$root/tests/proofs/std-e2e/src/abi_sum_roundtrip.sol"
cmp "$root/tests/e2e/abi-tuple-selector/main.sol" "$root/tests/proofs/std-e2e/src/abi_tuple_selector.sol"
cmp "$root/tests/e2e/abi-tuple-wire/main.sol" "$root/tests/proofs/std-e2e/src/abi_tuple_wire.sol"
cmp "$root/tests/e2e/abi-method-fields/main.sol" "$root/tests/proofs/std-e2e/src/abi_method_fields.sol"
cmp "$root/tests/e2e/generic-sum/main.sol" "$root/tests/proofs/std-e2e/src/generic_sum.sol"
cmp "$root/tests/e2e/generic-product/main.sol" "$root/tests/proofs/std-e2e/src/generic_product.sol"
cmp "$root/tests/e2e/abi-encode-types/main.sol" "$root/tests/proofs/std-e2e/src/abi_encode_types.sol"
cmp "$root/tests/e2e/abi-input-bounds/main.sol" "$root/tests/proofs/std-e2e/src/abi_input_bounds.sol"
cmp "$root/tests/e2e/abi-word-memory/main.sol" "$root/tests/proofs/std-e2e/src/abi_word_memory.sol"
cmp "$root/tests/e2e/abi-dyn-sum/main.sol" "$root/tests/proofs/std-e2e/src/abi_dyn_sum.sol"
check_std
check_template
check_std_laws
check_outcomes
check_entry_codecs
check_playground_token
check_playground_derived
check_playground_bonus_done
check_playground_bonus
check_playground_demo_hooks
check_playground_vaults
check_playground_reentrancy
check_playground_extensions
check_playground_mini_nft
check_project erc20-public Surface
check_project erc20 Fallback
check_tutorial
check_std_e2e
# The method theorems of a contract that calls an oracle through an interface, over std's laws of a
# typed call.
check_typed_calls() (
    echo 'Checking tests/proofs/typed-calls'
    project="$root/tests/proofs/typed-calls"
    scratch="$work/typed-calls"
    generated="$scratch/proofs/.solcore"
    log="$scratch/prove.log"

    export_clean "$project" "$scratch"
    seed_copy "$generated/StdProofs"
    TIMEFORMAT='clean solcore prove in tests/proofs/typed-calls: %3R s'
    time { prove || unexpected 'typed-calls project failed'; }
    check_std_copy
    test -s "$scratch/proofs/.lake/build/lib/lean/Sol/Main.olean"
    local test count=0
    for test in "$project"/proofs/TypedCallsTest/*.lean; do
        test -s "$scratch/proofs/.lake/build/lib/lean/TypedCallsTest/$(basename -- "$test" .lean).olean"
        count=$((count + 1))
    done
    echo "the typed-calls project and its $count tests built"
)
check_typed_calls
echo "all proof checks passed in $((SECONDS - start)) s"
