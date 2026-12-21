import Solcore.Prove.Load.Test.Main
import Solcore.Prove.Eval.Evaluator

/-! Executable copies of the programs emitted by `solcore_load`. The loader adds kernel
definitions without compiling them. Run the same reader, check its hash, body order,
sources and ledgers against the imported constants, then use the loader's prefix operation. -/

namespace Solcore.Prove.Eval.Test.Loaded

open Lean
open Solcore.Prove.Load
open Solcore.SourceSemantics

structure NamedProgram where
  program : Program
  functions : List String
  methods : List String

def own (library : Library) : NamedProgram where
  program := ⟨library.ownSignatures, library.definitions.toList.map Prod.snd,
    library.methods.toList.map Prod.snd⟩
  functions := library.definitions.toList.map Prod.fst
  methods := library.methods.toList.map Prod.fst

def extend (base : NamedProgram) (library : Library) : NamedProgram :=
  let added := own library
  ⟨base.program.extend added.program, base.functions ++ added.functions,
    base.methods ++ added.methods⟩

def ofD {α} (result : D α) : CoreM α :=
  match result with
  | .ok value => pure value
  | .error (.bad message) | .error (.form message) => throwError "{message}"

private def checkRegistration (library : Library) (name : Name) : CoreM Unit := do
  let some loaded := (libraries.getState (← getEnv)).find? (·.namespaceName == name)
    | throwError "no registration for {name}"
  unless library.hash == loaded.library.hash &&
      library.definitions.map Prod.fst == loaded.definitions &&
      library.methods.map Prod.fst == loaded.methods do
    throwError "reader disagrees with the hash or body table of {name}"

  let ids := Std.HashMap.ofList loaded.ids.toList
  let checkTerm (constant : Name) (value : Expr) : CoreM Unit := do
    let term ← ofExcept (resolveIds ids value)
    unless (← getConstInfo constant).value? == some term do
      throwError "executable data differs from {constant}"
  for (bodyName, body) in library.definitions.map (fun (n, d) => (n, d.body)) ++
      library.methods.map (fun (n, d) => (n, d.body)) do
    let constant := leanName name bodyName
    checkTerm (constant ++ `source) (toExpr body.source)
    checkTerm (constant ++ `requirements) (toExpr body.solvedRequirements)

private def readOn (base : Library) (path : System.FilePath) : CoreM Library := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  ofD (readLibrary (some base) json)

structure Programs where
  std : NamedProgram
  main : NamedProgram
  library : Library

open Lean.Elab.Term in
elab "evalFixtureDir%" : term => do
  return mkStrLit ((System.FilePath.mk (← getFileName)).parent.getD ".").toString

/-- Read the same two files as the imported loading commands. -/
def programs : CoreM Programs := do
  let directory : System.FilePath := evalFixtureDir%
  let prelude ← ofD readPrelude
  let documents := directory / "../../../../../crates/driver/tests/fixtures/sail"
  let std ← readOn prelude (documents / "std.sail.json")
  let main ← readOn std (documents / "128minierc20.sail.json")
  checkRegistration prelude `Sol.Prelude
  checkRegistration std `Sol.Std
  checkRegistration main `Sol.Main
  let stdProgram := extend (own prelude) std
  return ⟨stdProgram, extend stdProgram main, std⟩

end Solcore.Prove.Eval.Test.Loaded
