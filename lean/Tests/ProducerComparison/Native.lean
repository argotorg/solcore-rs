import Solcore.Prove.Load.SourcePrelude.Native
import Comparison.SourceChecks
import Solcore.Test.Frontend.FullSourceSelection.Fixture
import Comparison.SourceBodies
import Comparison.Prelude
import Comparison.Run
import Comparison.ObserverTest
import Solcore.Frontend.StandardWorkspace.Command

open Lean Solcore Solcore.Frontend Solcore.SourceSemantics Comparison

/-- A contract's members named by their path in the contract (`C.f`), as the SAIL writer names
them. -/
def namedMembers (k : FullSourceChecking.CheckedContract) (d : ProgramDeclaration) : ProgramDeclaration :=
  match k.members.find? (·.member.id == d.id) with
  | some m => {d with name := some (".".intercalate m.member.path)}
  | none => d

/-- The ids of a program and of its contracts' members. -/
def programIds (checked : CheckedProgram) (contracts : List FullSourceChecking.CheckedContract) : IO Unit := do
  let paths := Prove.Load.SourcePrelude.derivedNames checked (fun _ => true)
  ids checked.environment checked.signatures fun id => do
    let d ← paths.find? (·.id == id)
    return Prove.Load.NativeNames.qualify id d.path
  let members := contracts.flatMap fun k => (k.added.filter fun d => k.members.any (·.member.id == d.id)).map (namedMembers k)
  unless members.isEmpty do ids {checked.environment with declarations := members} checked.signatures

def projectRows (checked : CheckedProgram) (contracts : List FullSourceChecking.CheckedContract := []) : IO Unit := do
  programIds checked contracts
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
    | throw (IO.userError "compareNative is not inside a solcore-lean tree")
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

/-- The program in which a contract's checked members run: the contract's scope over the checked
program, its `hidden` declarations left out and its `added` ones after
(`Prepared.Contract.Surface.over`), its catalog (`Prepared.Contract.Surface.catalog`), and its
members' checked bodies. -/
def withMembers (c : CheckedProgram) (k : FullSourceChecking.CheckedContract) : Except String CheckedProgram := do
  let environment := {c.environment with
    declarations := c.environment.declarations.filter (!k.hidden.contains ·.id) ++ k.added.map (namedMembers k)}
  let signatures ← (appendSourceProfileSignatures environment {c.signatures with
    functions := c.signatures.functions.filter (!k.hidden.contains ·.id)
    dataTypes := c.signatures.dataTypes.filter (!k.hidden.contains ·.id)} k.added).mapError reprStr
  return {c with environment, signatures, functions := c.functions ++ k.members.map (·.checked)}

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
  match checked with
  | .error why => emit (unavailable "producerRefusal" why)
  | .ok c =>
    if mode == "structure" then return ← projectRows c contracts
    let ns ← if batch then do
        programIds c contracts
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
    -- A contract's member runs in its contract's scope.
    let perContract ← IO.ofExcept (contracts.mapM fun k => do return (k, withDictionaries (← withMembers c k)))
    for i in inputs do
      let program := (perContract.find? fun (k, _) => k.members.any fun m => ns.lookup (idKey m.member.id) == some i.entry)
        |>.map (·.2) |>.getD program
      emit (match execute program ns i with
        | .error why => unavailable "inputOrObservationRefusal" why
        | .ok r => r)
