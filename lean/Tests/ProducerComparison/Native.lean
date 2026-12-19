import Solcore.Prove.Load.SourcePrelude.Native
import Comparison.SourceChecks
import Solcore.Test.Frontend.FullSourceSelection.Fixture
import Comparison.SourceBodies
import Comparison.Prelude
import Comparison.Run
import Comparison.ObserverTest
import Solcore.Frontend.StandardWorkspace.Command

open Lean Solcore Solcore.Frontend Solcore.SourceSemantics Comparison

/-- Include contract-local ADTs, member signatures and marker implementations in
the identity table. They are published in addition to the module declarations. -/
def programIds (checked : CheckedProgram) (part : Prove.Load.SourcePrelude.Contracts.Part) : IO Unit := do
  let paths := Prove.Load.SourcePrelude.derivedNames checked (fun _ => true)
  ids checked.environment checked.signatures fun id => do
    let d ← paths.find? (·.id == id)
    return Prove.Load.NativeNames.qualify id d.path
  if part.functions.isEmpty && part.dataTypes.isEmpty && part.implementations.isEmpty then return
  let added := part.functions.map (·.id) ++ part.dataTypes.map (·.id) ++ part.implementations.map (·.id)
  let names ← IO.ofExcept (Prove.Load.NativeNames.publicNames checked.signatures added.contains)
  for (name, kind, id) in names.declarations do
    let marker := if kind == .implementation then Json.bool true else Json.null
    emit (json% {kind:"id", key:$(idKey id), name:$(name), impl:$(marker)})

def projectRows (checked : CheckedProgram) (part : Prove.Load.SourcePrelude.Contracts.Part) : IO Unit := do
  programIds checked part
  for o in part.leftOut do
    emit (json% {kind:"refused", name:$(o.name), qualified:true, file:"<generated>", reason:$(o.reason)})
  for f in checked.functions do
    if f.declaration.moduleId.library == .standard then continue
    let some sig := checked.signatures.functions.find? (·.id == f.declaration)
      | throw (IO.userError "lost checked signature")
    emit (bodyRow (idKey f.declaration ++ "/" ++ sig.name) sig.source.span.source.path (.ofChecked f))
  for m in checked.methods do
    if m.id.implementation.moduleId.library == .standard then continue
    let some sig := checked.signatures.implMethod? m.id | throw (IO.userError "lost checked method")
    emit (bodyRow (idKey m.id.implementation ++ "/" ++ sig.name)
      sig.source.span.source.path (.ofChecked m.checked))

/-- std checked on its own, as the source commands keep it: `SolcoreSource.Checked` in this tree's
build (`lake build SolcoreSourceChecked`), if it was checked from the same files as `standard`. -/
unsafe def checkedStd (standard : List Workspace.RawSourceFile) : IO (Option CheckedProgram) := do
  -- The binary is `Tests/ProducerComparison/.lake/native/bin/compareNative`.
  let some tree := (List.range 6).foldlM (fun (p : System.FilePath) _ => p.parent) (← IO.appPath)
    | throw (IO.userError "cannot locate the Lean package root from compareNative")
  let lib := tree / ".lake" / "build" / "lib" / "lean"
  unless ← (lib / "SolcoreSource" / "Checked.olean").pathExists do
    throw (IO.userError s!"{lib}/SolcoreSource/Checked.olean is missing: lake build SolcoreSourceChecked")
  -- The tree's toolchain, as `lean-toolchain` names it: the case runs in a folder of its own.
  let sysroot ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := tree }
  unless sysroot.exitCode == 0 do throw (IO.userError s!"lean --print-prefix: {sysroot.stderr}")
  initSearchPath sysroot.stdout.trimAscii.toString [lib]
  enableInitializersExecution
  let env ← importModules #[{ module := `SolcoreSource.Checked }] {} (trustLevel := 1024) (loadExts := true)
  let (some imported, some checked) :=
      (StandardWorkspace.importedStandard? env, StandardWorkspace.checkedStandard? env)
    | throw (IO.userError "SolcoreSource.Checked holds no checked std")
  let order := fun (a b : Workspace.RawSourceFile) => decide (a.path < b.path)
  return if imported.sources.mergeSort order == standard.mergeSort order then some checked else none

/-- A full-source case, as the source commands check a project: after std checked on its own, only
the project's headers, bodies and contracts (`checkProject`). A std other than the built one is
checked with the project, as one program. The checked contracts come with the program. -/
unsafe def checkFullSource (raw : Workspace.RawWorkspace) (standard : List Workspace.RawSourceFile) :
    IO (Except String (CheckedProgram × List FullSourceChecking.CheckedContract)) := do
  let render := fun (errors : List FullSourceChecking.Error) => String.intercalate "\n" (errors.map reprStr)
  match ← checkedStd standard with
  | some std => return do
    let (workspace, project) ← (StandardWorkspace.loadOwn raw).mapError reprStr
    let part ← (FullSourceChecking.checkProject std project workspace.entry.toModuleId).mapError render
    return (part.extend std, part.contracts)
  | none => return do
    let std ← (StandardWorkspace.prepareStandard standard).mapError reprStr
    let loaded ← (StandardWorkspace.load raw std).mapError reprStr
    (FullSourceChecking.checkEnvironmentWithContracts loaded.environment
      loaded.workspace.entry.toModuleId).mapError render

/-- The prelude's invocation dictionaries that `signatures` lacks, after its own. Each checked
method keeps the rules it was checked with as a prefix of the program's
(`MethodDictionary.headerSource?`). -/
def withInvocationDictionaries (signatures : ProgramSignatures) : ProgramSignatures :=
  let missing := Prove.Load.SourcePrelude.fragment.program.signatures.implementations.filter fun d =>
    !signatures.implementations.any (·.id == d.id)
  {signatures with implementations := signatures.implementations ++ missing
                   implRules := signatures.implRules ++ missing.map (·.implRule)}

unsafe def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let batch := args == ["--runs"]
  let j ← IO.ofExcept (Json.parse (← if batch then input.getLine else input.readToEnd))
  let mode ← IO.ofExcept (j.getObjValAs? String "mode")
  if mode == "sourceChecks" then return ← sourceCheckRows j
  if mode == "observerTest" then return ← IO.ofExcept checkObserver
  if mode == "std" then return ← survey (← rawFiles j "std")
  let entry ← IO.ofExcept (j.getObjValAs? String "sourceEntry")
  let raw : Workspace.RawWorkspace := ⟨entry, ← rawFiles j "sources", []⟩
  let profile ← IO.ofExcept (j.getObjValAs? String "nativeProfile")
  let full ← if profile == "fullSource" then some <$> checkFullSource raw (← rawFiles j "std") else pure none
  let contracts := match full with
    | some (.ok (_, contracts)) => contracts
    | _ => []
  let checked ← match profile.splitOn ":" with
    | ["fullSourceSelection"] => pure (Solcore.Test.FullSourceSelection.fixture raw)
    | ["fullSourceSelection", dep] => pure (Solcore.Test.FullSourceSelection.fixture raw (some dep))
    | ["fullSourceBodies"] => pure (checkSourceBodies raw (← rawFiles j "std"))
    | ["fullSource"] => pure ((full.getD (.error "unchecked")).map (·.1))
    | _ => do
      let standard ← match profile with
        | "compiler" => pure []
        | "reachableStd" | "sourcePrelude" => rawFiles j "std"
        | name => throw (IO.userError s!"unknown native profile {name}")
      pure <| do
        if profile == "sourcePrelude" then return ← Prelude.check raw standard
        let loaded ← (StandardReach.loadProgramWith raw standard).mapError reprStr
        (Frontend.checkLoadedProgram loaded).mapError reprStr
  let published := checked.bind fun c => do
    let modules := c.environment.modules.filter (·.id.library == .main)
    let part ← Prove.Load.SourcePrelude.Contracts.ofChecked c modules contracts
    return (part.extend c, part)
  match published with
  | .error why => emit (unavailable "producerRefusal" why)
  | .ok (c, part) =>
    if mode == "structure" then return ← projectRows c part
    let ns ← if batch then do
        programIds c part
        emit (json% {kind:"endOfNames"})
        (← IO.getStdout).flush
        IO.ofExcept (Json.parse (← input.getLine) >>= fromJson? (α := Names))
      else IO.ofExcept (j.getObjValAs? Names "names")
    let inputs ← if mode == "runs" || mode == "runMany" then IO.ofExcept (j.getObjValAs? (List Invocation) "invocations")
      else List.singleton <$> IO.ofExcept (j.getObjValAs? Invocation "invocation")
    -- A full-source program calls a function value through the prelude's `invokable`
    -- dictionaries, so it runs with their implementations and methods, as `Prelude.check`'s does.
    let withDictionaries := fun (c : CheckedProgram) =>
      Prelude.program { c with signatures := withInvocationDictionaries c.signatures }
    let program := if profile == "sourcePrelude" then Prelude.program c
      else if profile == "fullSource" then withDictionaries c
      else Program.ofChecked c
    for i in inputs do
      if let some o := part.leftOut.find? (·.name == i.entry) then
        let reason := (o.reason.dropPrefix? "refused by the writer: ").map (·.toString)
        emit (unavailable "writerRefusal" (reason.getD o.reason))
        continue
      emit (match execute program ns i with
        | .error why => unavailable "inputOrObservationRefusal" why
        | .ok r => r)
