import Comparison.Run
import Solcore.Prove.Load.Canonical
import Solcore.Prove.Load.PreludeDocument
import Solcore.Prove.Load.Lookup

/-! Independent SAIL reader for the contract corpus. Compare the two publishers'
canonical coordinates, retaining the full typed graph and requirement ledger. -/

open Solcore Solcore.Prove.Load Solcore.SourceSemantics Comparison Lean

private def own (l : Library) : Program :=
  ⟨l.ownSignatures, l.definitions.toList.map Prod.snd, l.methods.toList.map Prod.snd⟩

def main (paths : List String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let runs ← IO.ofExcept (fromJson? (α := List Invocation) j)
  let mut lib ← IO.ofExcept (readPrelude.mapError reprStr)
  let mut program := own lib
  let mut names := lib.ids.toList.map fun (n, _, id) => (idKey id, n)
  for path in paths do
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    lib ← IO.ofExcept ((readLibrary (some lib) doc).mapError reprStr)
    names := names ++ lib.ids.toList.map fun (n, _, id) => (idKey id, n)
    program := program.extend (own lib)
  for (key, name) in names do emit (json% {kind:"id", key:$(key), name:$(name)})
  let publicName := fun id => (program.signatures.functions.find? (·.id == id)).map (·.name)
  for (name, f) in lib.definitions do
    let canonical ← IO.ofExcept (canonicalBody publicName f.body)
    emit (bodyRow name "main.sol" canonical.body)
  for item in lib.leftOut do
    emit (json% {kind:"refused", name:$(item.name), file:"main.sol", reason:$(item.reason)})
  for i in runs do
    let result ← IO.ofExcept (execute program names i)
    emit (json% {kind:"run", entry:$(i.entry), result:$(result)})
