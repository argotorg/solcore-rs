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

def main : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let mode ← IO.ofExcept (j.getObjValAs? String "mode")
  if mode == "observerTest" then return ← IO.ofExcept checkObserver
  if mode == "std" then return ← survey (← rawFiles j "std")
  let entry ← IO.ofExcept (j.getObjValAs? String "sourceEntry")
  let raw : Workspace.RawWorkspace := ⟨entry, ← rawFiles j "sources", []⟩
  let profile ← IO.ofExcept (j.getObjValAs? String "nativeProfile")
  let standard ← match profile with
    | "compiler" => pure []
    | "reachableStd" | "sourcePrelude" => rawFiles j "std"
    | name => throw (IO.userError s!"unknown native profile {name}")
  let checked := do
    if profile == "sourcePrelude" then return ← Prelude.check raw standard
    let loaded ← (StandardReach.loadProgramWith raw standard).mapError reprStr
    (Frontend.checkLoadedProgram loaded).mapError reprStr
  match checked with
  | .error why => emit (unavailable "producerRefusal" why)
  | .ok c =>
    if mode == "structure" then return ← projectRows c
    let ns ← IO.ofExcept (j.getObjValAs? Names "names")
    let calls ← IO.ofExcept <| if mode == "runMany" then j.getObjValAs? (List Invocation) "invocations"
      else (fun call => [call]) <$> j.getObjValAs? Invocation "invocation"
    let p := if profile == "sourcePrelude" then Prelude.program c else .ofChecked c
    for i in calls do
      emit (match execute p ns i with
        | .error why => unavailable "inputOrObservationRefusal" why
        | .ok r => r)
