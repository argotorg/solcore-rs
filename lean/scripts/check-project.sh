#!/usr/bin/env bash
set -euo pipefail

# A proofs project over the tactic tests' fixture library (a small std and a library main on
# it), with the loaders `solcore prove` writes, and the check `solcore prove` runs after its
# build (`scripts/check-project-proofs.lean`). The planted std hash of a real project is
# checked by `../scripts/check-proofs.sh`.
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
fixtures="$root/Solcore/Prove/Tactic/Test/fixtures"
# The temporary proofs directory is three levels below this Lake package.
scratch=$(mktemp -d "$root/Tests/.check-project.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
proofs="$scratch/proofs"
mkdir -p "$proofs/.solcore/SolStd" "$proofs/.solcore/Sol"
cp "$root/lean-toolchain" "$proofs/"

document_hash() {
    sed -n 's/^ "hash": "\([0-9a-f]\{64\}\)",$/\1/p' "$1"
}
std_hash=$(document_hash "$fixtures/base.sail.json")
main_hash=$(document_hash "$fixtures/main.sail.json")
test -n "$std_hash" && test -n "$main_hash"

cat >"$proofs/lakefile.toml" <<'TOML'
name = "FixtureProofs"
defaultTargets = ["Main", "Sol", "SolStd"]
# A proof that keeps computing can exhaust memory. Limit each Lean process in MiB.
weakLeanArgs = ["-M", "8192"]

[[require]]
name = "solcore-lean"
path = "../../.."

[[lean_lib]]
name = "Main"

[[lean_lib]]
name = "Sol"
srcDir = ".solcore"
globs = ["Sol.+"]
needs = ["solcoreDocuments"]

[[lean_lib]]
name = "SolStd"
srcDir = ".solcore"
globs = ["SolStd.+"]
needs = ["solcoreDocuments"]

[[lean_lib]]
name = "Refused"
globs = ["Refused.+"]

[[input_dir]]
name = "solcoreDocuments"
path = ".solcore"
filter = {extension = ["json"]}
TOML

cat >"$proofs/Main.lean" <<'LEAN'
import Sol.Main

theorem isSame_definition_lookup :
    Sol.Main.own.functions[solcore_position% Sol.Main.main.isSame.definition]? =
      some Sol.Main.main.isSame.definition := rfl

theorem isSame_signature :
    Sol.Main.main.isSame.signature.parameters = [⟨"x", .word, false⟩, ⟨"y", .word, false⟩] ∧
    Sol.Main.main.isSame.signature.returnTypes = [.bool] := ⟨rfl, rfl⟩

theorem main_extends_std : Sol.Std.program.Extends Sol.Main.program := Sol.Main.extends

theorem isSame_body_admitted :
    @Solcore.Prove.Determinism.definitionOK .withFaults Sol.Main.main.isSame.definition.body := by
  have functions := (Bool.and_eq_true_iff.mp Sol.Main.faultCatalog.bodies).1
  exact List.all_eq_true.mp functions _ (Solcore.SourceSemantics.Program.definition_mem_extend
    (List.mem_of_getElem? isSame_definition_lookup))
LEAN

reset_build() {
    # Start each planted failure with a fresh build and the original documents.
    rm -rf -- "$proofs/.lake/build"
    cp "$fixtures/base.sail.json" "$proofs/.solcore/SolStd/std.sail.json"
    cp "$fixtures/main.sail.json" "$proofs/.solcore/Sol/main.sail.json"
    printf 'import Solcore.Prove.Project.Load\n\nsolcore_load_project Sol.Std from "std.sail.json" hash "%s"\n' \
        "$std_hash" >"$proofs/.solcore/SolStd/Std.lean"
    printf 'import Solcore.Prove.Project.Load\nimport SolStd.Std\n\nsolcore_load_project Sol.Main from "main.sail.json" hash "%s"\n' \
        "$main_hash" >"$proofs/.solcore/Sol/Main.lean"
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
for module in SolStd/Std Sol/Main Main; do
    test -f "$proofs/.lake/build/lib/lean/$module.olean"
done

# The check `solcore prove` runs after its build: the theorems of the listed files rest on
# Lean's three standard axioms only, and each module replays through the kernel.
proof_check() {
    (cd "$proofs" && lake env lean -j1 --run "$root/scripts/check-project-proofs.lean" v1 "$@")
}

expect_refusal() {
    local label=$1 expected=$2 status=0
    shift 2
    proof_check "$@" >"$scratch/check.out" 2>"$scratch/check.err" || status=$?
    if [[ $status -ne 1 || -s "$scratch/check.out" ]] || ! grep -Fq -- "$expected" "$scratch/check.err"; then
        cat "$scratch/check.out" "$scratch/check.err" >&2
        printf '%s: expected exit 1 and %s, got exit %s\n' "$label" "$expected" "$status" >&2
        exit 1
    fi
    printf '%s refused as expected\n' "$label"
}

proof_check Main.lean .solcore/Sol/Main.lean .solcore/SolStd/Std.lean >"$scratch/check.out"
grep -Exq 'solcore-proofs-v1 3 [1-9][0-9]*' "$scratch/check.out"
expect_refusal 'a loader left out of the list' 'unlisted project import Sol.Main' \
    Main.lean .solcore/SolStd/Std.lean

mkdir "$proofs/Refused"
cat >"$proofs/Refused/Unfinished.lean" <<'LEAN'
set_option warn.sorry false in
theorem unfinished : False := by sorry
LEAN
cat >"$proofs/Refused/Assumed.lean" <<'LEAN'
axiom extraPremise : False

opaque helper : False := extraPremise

theorem fromHelper : False := helper
LEAN
cat >"$proofs/Refused/Compiled.lean" <<'LEAN'
theorem compiled : (7 : Nat) = 7 := by native_decide
LEAN
cat >"$proofs/Refused/Unchecked.lean" <<'LEAN'
import Lean
open Lean

set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM <| addDecl (.thmDecl {
  name := `unchecked, levelParams := [], type := mkConst ``False,
  value := mkConst ``True.intro })

theorem viaUnchecked : False := unchecked
LEAN
cat >"$proofs/Refused/Outside.lean" <<'LEAN'
import Solcore.Test.ProofPolicy

theorem viaTest : 2 + 2 = 4 := Solcore.Test.ProofPolicy.plain
LEAN
(cd "$proofs" && lake --no-cache --no-ansi build Refused)
expect_refusal 'an unfinished proof' 'disallowed axiom sorryAx: unfinished -> sorryAx' \
    Refused/Unfinished.lean
expect_refusal 'an axiom behind a definition' \
    'disallowed axiom extraPremise: fromHelper -> helper -> extraPremise' Refused/Assumed.lean
expect_refusal 'a proof by compiled evaluation' 'disallowed axiom compiled._native.' \
    Refused/Compiled.lean
expect_refusal 'a proof the kernel did not check' \
    "kernel replay failed: while replaying declaration 'unchecked'" Refused/Unchecked.lean
expect_refusal 'a dependency outside the protected roots' \
    'dependency on a library module outside the protected roots (Solcore.Test.ProofPolicy): viaTest -> Solcore.Test.ProofPolicy.plain' \
    Refused/Outside.lean

# An unadmitted body still builds and imports. Replay the diagnosis from the
# compiled module, including when the matching source lives at a different root.
cat >"$proofs/Admission.lean" <<LEAN
import Solcore.Prove.Project.Load
import SolStd.Std

/-! Plant a fault-admission refusal in typed IR after reading the unchanged main
document. The current writer and loader produce monomorphic initialized lets. -/

open Lean Elab Command
open Solcore.Prove Solcore.Frontend.SourceInference

private def plantBinder : Node → Node
  | .statement n =>
    match n.form with
    | .letDecl b (some init) =>
      if b.name == "f" then
        .statement { n with form := .letDecl { b with scheme.quantified := [⟨0⟩] } (some init) }
      else .statement n
    | _ => .statement n
  | n => n

elab "plant_admission " id:ident " from " path:str &" hash " hash:str : command => do
  let doc ← Load.readDocument path hash
  let definitions ← doc.library.definitions.mapM fun (name, f) => do
    if name != "main:main.indirectHash" then return (name, f)
    let body := { f.body with source.nodes := f.body.source.nodes.map plantBinder }
    if let .error e := Load.validateBody body then throwError "{e}"
    return (name, { f with body })
  Project.loadDocument id { doc with library.definitions := definitions }

plant_admission Planted from ".solcore/Sol/main.sail.json"
  hash "$main_hash"

run_cmd do
  if (← getEnv).contains \`Planted.faultCatalog then
    throwError "unexpected certificate for the planted binder"
LEAN
mkdir "$scratch/src"
cp "$fixtures/main.sol" "$scratch/src/"
report='Planted has no fault catalog: main:main.indirectHash, occurrence 0: binderOK failed on an initialized let (a quantified variable is absent from its type)'
located="$report (main.sol:14:9, source statement 1 of indirectHash)"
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
grep -Fxq "$report (main.sol, source statement 1 of indirectHash)" "$scratch/import.log"
grep -Fxq "$located" "$scratch/import.log"

wrong_hash=0000000000000000000000000000000000000000000000000000000000000000
regenerate='Rerun `solcore prove` to regenerate the document and its loader, including the dependency import.'

reset_build
sed "s/^ \"hash\": \"$main_hash\"/ \"hash\": \"$wrong_hash\"/" \
    "$fixtures/main.sail.json" >"$proofs/.solcore/Sol/main.sail.json"
expect_failure 'mismatched main document' "the document's hash is $wrong_hash" "$regenerate"

reset_build
sed '/^import SolStd\.Std$/d' "$proofs/.solcore/Sol/Main.lean" >"$scratch/Main.lean"
mv "$scratch/Main.lean" "$proofs/.solcore/Sol/Main.lean"
expect_failure 'missing dependency import' \
    'it depends on library std, which is not loaded' "$regenerate"
