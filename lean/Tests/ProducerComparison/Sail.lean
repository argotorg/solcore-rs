import Comparison.Run
import Comparison.ObserverTest
import Solcore.Prove.Load.PreludeDocument
import Solcore.Prove.Load.Lookup

open Lean Solcore Comparison Solcore.Prove.Load SourceSemantics

namespace Sail

def readDoc (base : Library) (path : String) (profile : Frontend.SourceProfile) : IO Library := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept ((readLibrary (some base) j (profile := profile)).mapError reprStr)

def own (l : Library) : Program :=
  ⟨l.ownSignatures, l.definitions.toList.map Prod.snd, l.methods.toList.map Prod.snd⟩

def structureRows (l : Library) : IO Unit := do
  let file (n : String) := (l.origins[n]?).map (·.path) |>.getD "<generated>"
  for (n, f) in l.definitions do emit (bodyRow n (file n) f.body)
  for (n, m) in l.methods do emit (bodyRow n (file n) m.body)
  for item in l.leftOut do
    emit (json% {kind:"refused", name:$(item.name), file:$(file item.name), reason:$(item.reason)})

end Sail

def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let mode ← IO.ofExcept (j.getObjValAs? String "mode")
  -- `sourcePrelude` checks in the full-source profile too, with the prelude's declarations.
  let profile := if (j.getObjValAs? String "nativeProfile").toOption ∈ [some "fullSource", some "sourcePrelude"] then
    Frontend.SourceProfile.fullSource else .compiler
  if mode == "observerTest" then return ← IO.ofExcept checkObserver
  let pre ← IO.ofExcept (readPrelude.mapError reprStr)
  let mut base := pre
  let mut program := Sail.own pre
  let mut ns : Names := pre.ids.toList.map fun (n, _, id) => (idKey id, n)
  for path in args do
    try base ← Sail.readDoc base path profile
    catch err => return ← emit (unavailable "readerRefusal" err.toString)
    ns := ns ++ base.ids.toList.map fun (n, _, id) => (idKey id, n)
    program := program.extend (Sail.own base)
  if mode == "structure" then
    for (key, name) in ns do emit (json% {kind:"id", key:$(key), name:$(name)})
    return ← Sail.structureRows base
  let i ← IO.ofExcept (j.getObjValAs? Invocation "invocation")
  if let some item := base.leftOut.find? (·.name == i.entry) then
    return ← emit (unavailable "readerRefusal" item.reason)
  emit (match execute program ns i with
    | .ok r => r
    | .error why => unavailable "inputOrObservationRefusal" why)
