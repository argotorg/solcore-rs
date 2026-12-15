import Solcore.Prove.Load
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native
import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment
import Solcore.Frontend.StandardWorkspace.Command

/-! `SolcoreSource/std`, checked by solcore-lean's own frontend and published as `Sol.Std` over
the source prelude `Sol.NativePrelude`. The first command checks every body of std's own
declarations and lists those the checker refuses; the second publishes the checked program,
leaving the refused bodies out.

The module is not in the default build: checking std's bodies takes minutes even with the
checker compiled, and publishing does not complete yet, because the kernel's checks of the
published facts outgrow a Lean slot's memory. Run it from the repository root with the
checker's plugin:

```
lake build sourceChecker Solcore.Prove.Load.SourcePrelude.Native Solcore.Frontend.StandardWorkspace.Command
mkdir -p .lake/native-std/Tests/NativeStd
lake env lean --load-dynlib=.lake/build/sourceChecker/solcore_x2dlean_Solcore_Frontend_StandardWorkspace_Command.dylib \
  -o .lake/native-std/Tests/NativeStd/Std.olean Tests/NativeStd/Std.lean
```
-/

namespace Solcore.Prove.Load.Test.NativeStd
open Lean Elab Command Frontend

/-- Check every body of std's own declarations; a refused body is left out with the error. -/
def checkStd (env : ProgramEnvironment) (sig : ProgramSignatures) (own : Resolved.DeclarationId → Bool)
    (names : PublicNames) : Except String CheckedProgram × Array LeftOut := Id.run do
  let nameOf := fun (id : Resolved.DeclarationId) =>
    ((names.declarations.find? (·.2.2 == id)).map (·.1)).getD (reprStr id)
  let mut functions := #[]
  let mut methods := #[]
  let mut leftOut : Array LeftOut := #[]
  for f in sig.functions.filter (own ·.id) do
    match Frontend.SourcePrelude.checkFunctionBody env sig f with
    | .ok c => functions := functions.push c
    | .error e => leftOut := leftOut.push ⟨nameOf f.id, "body", reprStr e⟩
  for t in (implementationMethodCheckTargets sig).filter (own ·.implementation.id) do
    let some name := (names.methods.find? (·.2 == t.method.id)).map (·.1)
      | return (.error s!"no name for a method of {reprStr t.implementation.id}", leftOut)
    let f := match sig.trait? t.method.traitMethod.trait with
      | some trait => t.implementation.functionSignatureOfMethodWithTrait trait t.method
      | none => t.implementation.functionSignatureOfMethod t.method
    match Frontend.SourcePrelude.checkFunctionBody env sig f with
    | .ok c => methods := methods.push { id := t.method.id, checked := c, headerRules := sig.resolutionRules }
    | .error e => leftOut := leftOut.push ⟨name, "body", reprStr e⟩
  return (.ok ⟨env, sig, functions.toList, methods.toList⟩, leftOut)

end Solcore.Prove.Load.Test.NativeStd

open Lean Elab Command Solcore Frontend Prove Load Test.NativeStd

solcore_load_source_prelude Sol.NativePrelude

/-- std's own declarations: those of the standard library outside the builtin sum module, whose
declarations the prelude publishes. -/
def ownStd (id : Resolved.DeclarationId) : Bool :=
  id.moduleId.library == .standard && !isBuiltinSumModule id.moduleId

-- Check std. The checked program is kept under `Sol.Std` for the next command; the bodies the
-- checker refuses are listed with its error.
run_cmd do
  let some base := (libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.NativePrelude)
    | throwError "the source prelude is not loaded"
  let files ← StandardWorkspace.readStandard ((← IO.currentDir) / "SolcoreSource" / "std").toString
  let std ← ofExcept <| (StandardWorkspace.prepareStandard files).mapError reprStr
  let client := Workspace.RawWorkspace.mk "client.sol" [⟨"client.sol", "pragma solcore; import * from std;"⟩] []
  let loaded ← ofExcept <| (StandardWorkspace.load client std).mapError reprStr
  let env ← ofExcept <| Frontend.SourcePrelude.prepareEnvironment
    (loaded.withSourceProfile .fullSource).environment
  let heads ← ofExcept <| (buildSourceProfileSignatures env).mapError reprStr
  let sig ← SourcePrelude.prepareSignatures base heads
  let names ← ofExcept (NativeNames.publicNames sig ownStd)
  let (checked, leftOut) := checkStd env sig ownStd names
  let checked ← ofExcept checked
  logInfo m!"std: {checked.functions.length} functions and {checked.methods.length} methods checked, \
    {leftOut.size} bodies refused"
  for entry in leftOut do logInfo m!"refused {entry.name}: {entry.reason}"
  modifyEnv (StandardWorkspace.checkedProjects.addEntry · (`Sol.Std, checked))

-- Publish the checked std. A refused body is left out; the message above gives its error.
run_cmd do
  let some base := (libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.NativePrelude)
    | throwError "the source prelude is not loaded"
  let some checked := (StandardWorkspace.checkedProjects.getState (← getEnv)).find? `Sol.Std
    | throwError "std is not checked"
  let files ← StandardWorkspace.readStandard ((← IO.currentDir) / "SolcoreSource" / "std").toString
  let names ← ofExcept (NativeNames.publicNames checked.signatures ownStd)
  let functions := names.declarations.filter fun (_, kind, id) =>
    kind == .function && !checked.functions.any (·.declaration == id)
  let methods := names.methods.filter fun (_, id) => !checked.methods.any (·.id == id)
  let leftOut := (functions.map (·.1) ++ methods.map (·.1)).map fun name =>
    ({ name, what := "body", reason := "refused by the checker" } : LeftOut)
  let some module := (checked.signatures.functions.find? fun f =>
      ownStd f.id && f.id.moduleId.path.render == "std").map (·.id.moduleId)
    | throwError "std has no module std"
  SourcePrelude.publishSource (mkIdent `Sol.Std) checked base ⟨"std", "native"⟩ module files
    (leftOut := leftOut)
