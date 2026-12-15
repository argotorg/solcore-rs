import Comparison.SourceChecks
import Solcore.Test.Frontend.FullSourceSelection.Fixture
import Comparison.SourceBodies
import Comparison.Prelude
import Comparison.Run
import Comparison.ObserverTest

open Lean Solcore Solcore.Frontend Solcore.SourceSemantics Comparison

def projectRows (checked : CheckedProgram) : IO Unit := do
  ids checked.environment checked.signatures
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

def main (args : List String) : IO Unit := do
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
  let checked ← match profile.splitOn ":" with
    | ["fullSourceSelection"] => pure (Solcore.Test.FullSourceSelection.fixture raw)
    | ["fullSourceSelection", dep] => pure (Solcore.Test.FullSourceSelection.fixture raw (some dep))
    | ["fullSourceBodies"] => pure (checkSourceBodies raw (← rawFiles j "std"))
    | _ => do
      let standard ← match profile with
        | "compiler" => pure []
        | "reachableStd" | "fullSource" | "sourcePrelude" => rawFiles j "std"
        | name => throw (IO.userError s!"unknown native profile {name}")
      pure <| do
        if profile == "sourcePrelude" then return ← Prelude.check raw standard
        let loaded ← (StandardReach.loadProgramWith raw standard).mapError reprStr
        if profile == "fullSource" then return ← checkExecutableSource loaded
        (Frontend.checkLoadedProgram loaded).mapError reprStr
  match checked with
  | .error why => emit (unavailable "producerRefusal" why)
  | .ok c =>
    if mode == "structure" then return ← projectRows c
    let ns ← if batch then do
        ids c.environment c.signatures
        emit (json% {kind:"endOfNames"})
        (← IO.getStdout).flush
        IO.ofExcept (Json.parse (← input.getLine) >>= fromJson? (α := Names))
      else IO.ofExcept (j.getObjValAs? Names "names")
    let inputs ← if mode == "runs" || mode == "runMany" then IO.ofExcept (j.getObjValAs? (List Invocation) "invocations")
      else List.singleton <$> IO.ofExcept (j.getObjValAs? Invocation "invocation")
    -- A full-source program calls a function value through the prelude's `invokable`
    -- dictionaries, so it runs with their implementations and methods, as `Prelude.check`'s does.
    let dictionaries := Prove.Load.SourcePrelude.fragment.program.signatures.implementations
    let withDictionaries : CheckedProgram :=
      { c with signatures := Prove.Load.SourcePrelude.withInheritedImplementations dictionaries c.signatures }
    let program := if profile == "sourcePrelude" then Prelude.program c
      else if profile == "fullSource" then Prelude.program withDictionaries
      else Program.ofChecked c
    for i in inputs do
      emit (match execute program ns i with
        | .error why => unavailable "inputOrObservationRefusal" why
        | .ok r => r)
