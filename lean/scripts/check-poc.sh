#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")/.." && pwd)
compiler=${SOLCORE:-/Users/y_nak/github.com/Y-Nak/solcore-lean/.upstream/prove-poc-20261204/wt/rs/target/debug/solcore}
compiler=$(command -v -- "$compiler") || { echo "Set SOLCORE to the built solcore binary" >&2; exit 1; }
compiler=$(cd -- "$(dirname -- "$compiler")" && pwd)/$(basename -- "$compiler")
export LAKE_NO_CACHE=true
unset SOLCORE_STD

prove() { (cd "$scratch" && "$compiler" prove) >"$log" 2>&1; }
unexpected() { cat "$log" >&2; echo "$*" >&2; exit 1; }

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
    } | (cd "$proofs" && lake env lean --stdin) > "$scratch/axioms" || { cat "$scratch/axioms" >&2; exit 1; }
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
    (cd "$proofs" && lake env lean --stdin) <<'LEAN'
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
    (cd "$proofs" && lake env lean "$check")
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
    if (cd "$proofs" && lake env lean PlantedEntry.lean) > "$log" 2>&1; then
        unexpected 'approve with false output unexpectedly built'
    fi
    grep -Eq '^PlantedEntry.lean:[0-9]+:[0-9]+: error: .*runtime entry statement' "$log" ||
        unexpected 'approve output plant did not fail at the dispatch tactic'
    echo 'public approve output plant rejected at solcore_dispatch'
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
        cmp "$expected/Sol/std.sail.json" "$generated/Sol/std.sail.json"
        cmp "$expected/Sol/Std.lean" "$generated/Sol/Std.lean"
    else
        diff -ru "$expected" "$generated"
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

check_project() (
    project="$root/examples/$1"
    test_module=$2
    echo "Checking examples/$1"
    # A sibling preserves the project's local Lake dependency.
    scratch=$(mktemp -d "$root/examples/.check-poc.XXXXXX")
    trap 'rm -rf -- "$scratch"' EXIT
    proofs="$scratch/proofs"
    expected="$project/proofs/.solcore"
    generated="$proofs/.solcore"
    log="$scratch/prove.log"

    (cd "$project" && tar --exclude './proofs/.lake' --exclude './proofs/.solcore' \
        --exclude './proofs/lake-manifest.json' -cf - .) | (cd "$scratch" && tar -xf -)

    TIMEFORMAT='clean solcore prove: %3R s'
    time { prove || unexpected 'clean project failed'; }
    diff -ru "$expected" "$generated"
    for module in Sol/Std Sol/Main Main Main/Every Main/Regression "Main/$test_module"; do
        test -s "$proofs/.lake/build/lib/lean/$module.olean"
    done
    # Search authored and generated inputs, including hidden files, independently of Lean warnings.
    if grep -rnw --exclude-dir=.lake -- sorry "$project"; then
        echo 'unfinished proof in the project' >&2; exit 1
    else
        status=$?; [[ $status == 1 ]] || exit "$status"
    fi
    echo 'generated files match and all project proofs built'
    check_theorems "$1"
    if [[ $1 == erc20 ]]; then check_plants; else check_runtime_entries; fi
)

# Both packages elaborate these same proofs against their own generated Sol.Main.
for file in Main.lean Main/{Approve,Calls,Every,Fields,Mint,Regression,State,Transfer}.lean; do
    cmp "$root/examples/erc20/proofs/$file" "$root/examples/erc20-public/proofs/$file"
done
check_project erc20-public Surface
check_project erc20 Fallback
