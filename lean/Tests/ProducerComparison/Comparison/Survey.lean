import Comparison.Structure
import Solcore.Frontend.StandardReach
import Solcore.Prove.Load.Catalog
import Solcore.SourceSemantics.ProgramCheckingSoundness
import Lean.Elab.Term

open Lean Solcore Solcore.Frontend
namespace Comparison

/-- Test-only access to the checker's collectors. A body survey can retain formable heads
even when the whole-program check would return only a signature diagnostic. -/
elab "collector% " n:ident : term => do
  let env ← getEnv
  let [k] := env.constants.toList.filterMap (fun (k, _) =>
    if privateToUserName? k == some n.getId then some k else none)
    | throwError "missing or ambiguous checker collector {n}"
  return mkConst k

def surveySignatures (env : ProgramEnvironment) : ProgramSignatures := Id.run do
  let ts := (collector% Solcore.Frontend.collectProgramTraits) env env.declarations
    ((collector% Solcore.Frontend.ProgramTraitBuildState.mk) [] [] [])
  let traits := (collector% Solcore.Frontend.ProgramTraitBuildState.traits) ts
  let s := (collector% Solcore.Frontend.collectProgramSignatures) env traits env.declarations
    ((collector% Solcore.Frontend.ProgramSignatureBuildState.mk) [] [] [] [] [])
  let impls := ((collector% Solcore.Frontend.ProgramSignatureBuildState.implementations) s).map
    (ProgramImplementationSignature.closeUnderSuperclasses traits)
  return {
    functions := ((collector% Solcore.Frontend.ProgramSignatureBuildState.functions) s).map
      (ProgramFunctionSignature.closeUnderSuperclasses traits)
    implementations := impls, implRules := impls.map (·.implRule)
    traits := traits.map (ProgramTraitSignature.closeMethodsUnderSuperclasses traits)
    dataTypes := (collector% Solcore.Frontend.ProgramSignatureBuildState.dataTypes) s
    contracts := (collector% Solcore.Frontend.ProgramSignatureBuildState.contracts) s }

/-- Each declaration's identity, stem and leaf. A function that has a data type's name in its
module also gets the name the loader gives it (`sharedFunctionName`). -/
def ids (env : ProgramEnvironment) (sig : ProgramSignatures)
    (generated : Resolved.DeclarationId → Option String := fun _ => none) : IO Unit := do
  let dataNames : Std.HashSet String :=
    sig.dataTypes.foldl (fun s t => s.insert (moduleName t.id.moduleId ++ "." ++ t.name)) {}
  for d in env.declarations do
    let stem := moduleName d.id.moduleId ++ "."
    let shared := d.name.isSome && sig.functions.any (·.id == d.id) && dataNames.contains (stem ++ d.name.getD "")
    let head := sig.implementations.find? (·.id == d.id) |>.map (toJson ·.head)
    let details := match d.source.value with
      | .impl i => json% {trait:$(i.value.traitName.value), resolved:$(head), parameters:$(d.genericParameters),
          arguments:$(i.value.headArguments.elements.toList.map fun (t : Syntax.TypeExpr) => [t.span.startByte, t.span.endByte])}
      | _ => Json.null
    let row := json% {kind:"id", key:$(idKey d.id), stem:$(stem), leaf:$(d.name),
      file:$(d.source.span.source.path), impl:$(details)}
    if let some name := generated d.id then
      emit (row.setObjVal! "name" (toJson name))
      continue
    emit (if shared then row.setObjVal! "name" (toJson (Prove.Load.sharedFunctionName (stem ++ d.name.getD ""))) else row)

def survey (files : List Workspace.RawSourceFile) : IO Unit := do
  let parse f := IO.ofExcept ((StandardReach.parseStandard f).mapError reprStr)
  let sources ← files.mapM parse
  let builtin ← parse ⟨builtinSumPath ++ ".solc", builtinSumSource⟩
  let raw : Workspace.RawWorkspace := ⟨"client.sol", [⟨"client.sol","pragma solcore; import * from std;"⟩], []⟩
  let ws ← IO.ofExcept ((Workspace.validate raw).mapError reprStr)
  let some m := ws.files.head? | throw (IO.userError "missing client")
  let client ← IO.ofExcept ((StandardReach.parseWithin m).mapError reprStr)
  let env ← IO.ofExcept ((buildProgramEnvironment (client :: sources ++ [builtin])).mapError reprStr)
  let sig := surveySignatures env
  ids env sig
  let methods := (implementationMethodCheckTargets sig).map fun t =>
    match sig.trait? t.method.traitMethod.trait with
    | some trait => t.implementation.functionSignatureOfMethodWithTrait trait t.method
    | none => t.implementation.functionSignatureOfMethod t.method
  for f in sig.functions ++ methods do
    let name := idKey f.id ++ "/" ++ f.name
    let file := f.source.span.source.path
    match SourceInference.checkFunctionBody env sig f with
    | .ok checked => emit (bodyRow name file (.ofChecked checked))
    | .error e => emit (json% {kind:"refused", name:$(name), file:$(file), reason:$(reprStr e)})

def rawFiles (request : Json) (key : String) : IO (List Workspace.RawSourceFile) := do
  let files ← IO.ofExcept (request.getObjValAs? (List (String × String)) key)
  return files.map fun (path, content) => ⟨path, content⟩

end Comparison
