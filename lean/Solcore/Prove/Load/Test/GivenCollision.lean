import Solcore.Prove.Load
import Solcore.Prove.Eval

/-! Two givens of one callee that become one goal with two different evidences. The Rust compiler
writes the two SAIL fixtures in `fixtures/given-collision` from the adjacent `.sol` files. In each,
`Marker` has implementations at two function types that the Rust compiler distinguishes and the
reader treats as one (`fn(word, word)` and `fn((word, word))`, or `fn()` and `fn(())`). The function
`selected` calls `pick(z, x)`, whose body takes `Marker` at `x` as its second given (`{"given":1}`).
The Rust compiler's code returns 11 there. The relation's first-match lookup would take the first
given's implementation (22). The evaluator gives no run instead, with its own reason, so no
theorem states 22. Calls that name one implementation keep their values. -/

namespace Solcore.Prove.Load.Test.GivenCollision

open Frontend SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- What the evaluator gives for the function `name` of the document, called with nothing. -/
private def observed (p : Program) (lib : Library) (name : String) : String := Id.run do
  let some (_, signature) := lib.functions.find? (·.1 == name) | return "missing"
  let some body := functionInstance? p (.ofSubstitution signature []) | return "no instance"
  match (invokeBody p body [] []).outcome ⟨[], default⟩ with
  | some (.ok (.word w), _) => return s!"word {w.val}"
  | some (.error (.refused why), _) => return s!"refused {reprStr why}"
  | _ => return "other"

private def check (file : String) (module : String) : IO Unit := do
  let pre ← IO.ofExcept (readPrelude.mapError reprStr)
  let path := (← IO.currentDir) / "Solcore/Prove/Load/Test/fixtures/given-collision" / file
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let lib ← IO.ofExcept ((readLibrary (some pre) json).mapError reprStr)
  unless lib.leftOut.isEmpty do throw (IO.userError s!"{file}: a body was left out")
  let p := pre.ownProgram.extend lib.ownProgram
  let results := ["direct1", "direct2", "selected"].map fun name =>
    observed p lib s!"main:{module}.{name}"
  let expected := ["word 11", "word 22",
    s!"refused {reprStr (Refusal.failed "a goal with two evidences in a dictionary")}"]
  unless results == expected do throw (IO.userError s!"{file}: {results}")

#eval check "via.sail.json" "via"
#eval check "unit.sail.json" "unit"

end Solcore.Prove.Load.Test.GivenCollision
