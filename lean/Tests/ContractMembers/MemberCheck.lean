import Comparison.Survey
import Comparison.Run
import Solcore.Prove.Load.Canonical
import Solcore.Frontend.Prepared
import Solcore.Frontend.StandardWorkspace

/-! Independently check native contract bodies and run them on the producer-comparison inputs. -/

open Solcore Solcore.Frontend Solcore.Frontend.Prepared Lean Comparison
open Solcore.Frontend.SourceInference

namespace MemberCheck

private def get {ε α : Type} [Repr ε] (x : Except ε α) := IO.ofExcept (x.mapError reprStr)

/-- Use the same diagnostic boundary as the whole-std survey. The production API
requires the caller's complete checked signatures. -/
private def headers : ProgramEnvironment → ProgramSignatures := collector% Comparison.surveySignatures

/-- These clients add functions and local data only. Reuse the standard headers and
resolve each client declaration against the full scoped environment. -/
private def memberHeaders (env : ProgramEnvironment) (base : ProgramSignatures) :
    IO ProgramSignatures := do
  let own := env.declarations.filter (·.id.moduleId.library == .main)
  let state := (collector% Solcore.Frontend.collectProgramSignatures) env base.traits own
    ((collector% Solcore.Frontend.ProgramSignatureBuildState.mk) [] [] [] [] [])
  let errors := (collector% Solcore.Frontend.ProgramSignatureBuildState.errors) state
  unless errors.isEmpty do throw (IO.userError (reprStr errors))
  return {base with
    functions := ((collector% Solcore.Frontend.ProgramSignatureBuildState.functions) state).map
      (ProgramFunctionSignature.closeUnderSuperclasses base.traits) ++ base.functions
    dataTypes := (collector% Solcore.Frontend.ProgramSignatureBuildState.dataTypes) state ++ base.dataTypes
    contracts := (collector% Solcore.Frontend.ProgramSignatureBuildState.contracts) state ++ base.contracts}

private def evidenceIds : TypedTraitResolution.Evidence → List Resolved.DeclarationId
  | .byAssumption _ => []
  | .byImpl _ impl es =>
    (match impl with | .declaration id => [id] | _ => []) ++ es.flatMap evidenceIds

private def dependencies (f : CheckedFunction) : List Resolved.DeclarationId :=
  let direct := f.typedBody.nodes.filterMap fun
    | .expression {form := .reference _ (.declaration i), ..} => some i.declaration
    | _ => none
  direct ++ f.solvedRequirements.flatMap fun r => match r.evidence with
    | .implementation e => evidenceIds e
    | .assumption _ => []

structure Bodies where
  seen : List Resolved.DeclarationId := []
  functions : List CheckedFunction := []
  methods : List CheckedImplementationMethod := []

structure Prefix where
  env : ProgramEnvironment
  signatures : ProgramSignatures
  cache : IO.Ref Bodies
  strict : Bool

/-- Follow native declaration references and complete selected dictionaries.
The test never imports a SAIL definition into the native prefix. -/
private def Prefix.reachable (p : Prefix) (seeds : List CheckedFunction) : IO Bodies := do
  let mut lib ← p.cache.get
  let mut pending := seeds.flatMap dependencies
  for _ in [:p.env.declarations.length + 1] do
    let ids := pending.eraseDups.filter fun id => id.moduleId.library == .standard && !lib.seen.contains id
    if ids.isEmpty then break
    pending := []
    for id in ids do
      lib := {lib with seen := id :: lib.seen}
      if let some f := p.signatures.functions.find? (·.id == id) then
        match checkFullSourceFunctionBody p.env p.signatures f with
        | .ok body =>
          lib := {lib with functions := body :: lib.functions}
          pending := dependencies body ++ pending
        | .error e => emit (json% {kind:"dependency", name:$(idKey id ++ "/" ++ f.name), reason:$(reprStr e)})
      if let some impl := p.signatures.implementations.find? (·.id == id) then
        for m in impl.methods do
          let f := match p.signatures.trait? m.traitMethod.trait with
            | some t => impl.functionSignatureOfMethodWithTrait t m
            | none => impl.functionSignatureOfMethod m
          match checkFullSourceFunctionBody p.env p.signatures f with
          | .ok body =>
            lib := {lib with methods := ⟨m.id, body, p.signatures.resolutionRules⟩ :: lib.methods}
            pending := dependencies body ++ pending
          | .error e => emit (json% {kind:"dependency", name:$(idKey id ++ "/" ++ m.name), reason:$(reprStr e)})
  p.cache.set lib
  return lib

structure Case where
  label : String
  path : String
  runs : List Invocation
  /-- Optional subset for the closed word-storage fixture. -/
  members : Option (List String) := none
  deriving FromJson

private def reportError (label : String) (e : Contract.Error) : IO Unit := do
  let span := match e with
    | .preparation (.mappingInitializer s) | .field (.wholeMapping s) | .inference s _ => some s
    | _ => none
  emit (json% {kind:"error", case:$(label), error:$(reprStr e), span:$(span.map (fun s => [s.startByte,s.endByte]))})

private def project (std : StandardWorkspace.Standard) (base : Prefix) (test : Case) : IO Unit := do
  let text ← IO.FS.readFile test.path
  let loaded ← get (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", text⟩], []⟩ std)
  let env := (loaded.withSourceProfile .fullSource).environment
  let some src := env.modules.find? (·.id.library == .main) | throw (IO.userError "missing main")
  let m ← match prepareModule src with
    | .ok m => pure m
    | .error e =>
      let spans := match e with
        | .runtimeMain cs => cs.flatMap fun (c : RuntimeConflict) =>
          [[c.memberSpan.startByte,c.memberSpan.endByte],[c.mainSpan.startByte,c.mainSpan.endByte]]
        | .mappingInitializer s => [[s.startByte,s.endByte]]
        | _ => []
      emit (json% {kind:"error", case:$(test.label), error:$(reprStr e), spans:$(spans)})
      return
  for d in m.declarations do
    let .contract _ runtime := d.head | continue
    let c ← match Contract.surface m env d.origin.key with
      | .ok c => pure c
      | .error e => reportError test.label e; continue
    let sig ← if base.strict then get (buildProgramSignatures c.environment)
      else memberHeaders c.environment base.signatures
    let toName := fun key => (m.find? key).map fun row => moduleName src.id ++ "." ++ String.intercalate "." row.path
    emit (json% {kind:"scope", case:$(test.label), contract:$(String.intercalate "." d.path),
      runtime:$(toName runtime), publicMembers:$((m.publicMembers d.origin.key).map fun (k,_) => toName k),
      fallback:$((m.fallbackMember? d.origin.key).map fun (k,f) =>
        json% {function:$(toName k), payable:$(f.value.payableMarker.isSome)})})
    -- Contract-member identities have a qualified public path and a local usable spelling.
    let names : Names := c.members.map fun f =>
      (idKey f.id, moduleName f.id.moduleId ++ "." ++ String.intercalate "." f.path)
    ids {c.environment with declarations := c.environment.declarations.filter fun f =>
      !(names.lookup (idKey f.id)).isSome} sig
    for (key, name) in names do emit (json% {kind:"id", key:$(key), name:$(name)})
    let ns := names ++ (c.environment.declarations.filterMap fun f =>
      f.name.map fun n => (idKey f.id, moduleName f.id.moduleId ++ "." ++ n))
    let publicSigs := c.publicSignatures sig
    let publicName := fun id => (publicSigs.functions.find? (·.id == id)).map (·.name)
    let mut checked := #[]
    for f in c.members do
      if let some wanted := test.members then
        unless wanted.contains (String.intercalate "." f.path) do continue
      let name := idKey f.id ++ "/" ++ String.intercalate "." f.path
      match c.checkMember sig f with
      | .error e =>
        reportError test.label e
        emit (json% {kind:"refused", name:$(name), file:"main.sol", reason:$(reprStr e)})
      | .ok r =>
        checked := checked.push r.checked
        let canonical ← IO.ofExcept (Prove.Load.canonicalBody publicName (.ofChecked r.checked))
        emit (bodyRow name "main.sol" canonical.body)
        for (root, assignment) in r.origins do
          emit (json% {kind:"origin", root:$(root.occurrenceId.index), field:$(assignment.field.member),
            name:$(assignment.originName), statement:$(toJson assignment.statement.span)})
    let written := sig.functions.filterMap fun f =>
      if f.id.moduleId.library == .main && !(names.lookup (idKey f.id)).isSome then
        (checkFullSourceFunctionBody env sig f).toOption else none
    let bodies := written ++ checked.toList
    let lib ← if test.runs.isEmpty then base.cache.get else base.reachable bodies
    let program := SourceSemantics.Program.ofChecked ⟨c.environment, publicSigs, lib.functions ++ bodies, lib.methods⟩
    for i in test.runs do
      unless (names.any (·.2 == i.entry)) do continue
      let result := match execute program ns i with
        | .ok j => j
        | .error why => unavailable "inputOrObservationRefusal" why
      emit (json% {kind:"run", entry:$(i.entry), result:$(result)})

end MemberCheck

def main (args : List String) : IO Unit := do
  let root :: request :: flags := args | throw (IO.userError "expected std root and request")
  unless flags.isEmpty || flags == ["--word-storage"] do throw (IO.userError "unexpected options")
  let wordFixture := !flags.isEmpty
  let sources ← if wordFixture then do
      let fixture ← StandardWorkspace.readProject root (System.FilePath.mk root / "std.sol")
      pure fixture.mainSources
    else StandardWorkspace.readStandard root
  let std ← IO.ofExcept ((StandardWorkspace.prepareStandard sources).mapError reprStr)
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile request))
  let tests ← IO.ofExcept (fromJson? (α := List MemberCheck.Case) j)
  let env := {← IO.ofExcept ((buildProgramEnvironment std.files).mapError reprStr) with profile := .fullSource}
  let (sigs, complete) ← match buildProgramSignatures env with
    | .ok sigs => pure (sigs, true)
    | .error es => do
      if wordFixture then throw (IO.userError (reprStr es))
      IO.eprintln s!"Strict std header errors ({es.length}). Comparing with the formable headers:"
      for e in es do IO.eprintln ("  " ++ ((reprStr e).splitOn "\n").headD "")
      pure (MemberCheck.headers env, false)
  let base : MemberCheck.Prefix := ⟨env, sigs, ← IO.mkRef {}, complete⟩
  for t in tests do MemberCheck.project std base t
