import Solcore.Prove.Load
import Solcore.Prove.Eval

/-! `Int.fromInteger` at `word`, at `uint256`, at a program's type and at a type parameter. The
Rust compiler's SAIL fixture in `fixtures/from-integer` comes from the adjacent `.sol` file and
depends on the driver tests' document of std. It calls `Int.fromInteger` in `convWord`, `convU256`,
`convEven` and `convAny<t>`, which `anyWord`, `anyU256` and `anyEven` call at the three types.
Each takes its integer as a `comptime` parameter. At `word` the Rust compiler gives the integer's
word. The `uint256` implementation wraps it in `uint256` and the `Even` implementation doubles it.
An integer outside the range of `uint256` reaches std's `panic(0x11)`. The Rust compiler rejects
such a `comptime` call and the evaluator gives the halt. At a builtin fixed-width type, which no
document reaches through `Int.fromInteger`, converting an out-of-range integer gives no value. -/

namespace Solcore.Prove.Load.Test.FromInteger

open Frontend SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- A word, or a constructed value holding one word, as text. -/
private def shown : Value → String
  | .word w => s!"word {w.val}"
  | .constructed _ [.word w] => s!"one word {w.val}"
  | _ => "another value"

/-- What the evaluator gives for the function `name` of the document on the integer `x`. -/
private def observed (p : Program) (lib : Library) (name : String) (x : Int) : String := Id.run do
  let some (_, signature) := lib.functions.find? (·.1 == name) | return "missing"
  let some body := functionInstance? p (.ofSubstitution signature []) | return "no instance"
  match (invokeBody p body [] [.integer x]).outcome ⟨[], default⟩ with
  | some (.ok value, _) => return shown value
  | some (.error (.refused why), _) => return s!"refused {reprStr why}"
  | some (.error (.fault (.halted _)), _) => return "halts"
  | _ => return "other"

private def check : IO Unit := do
  let ofD {α : Type} (result : D α) : IO α := IO.ofExcept (result.mapError reprStr)
  let pre ← ofD readPrelude
  let read (path : String) : IO Lean.Json := do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile ((← IO.currentDir) / path)))
  let std ← ofD (readLibrary (some pre)
    (← read "../crates/driver/tests/fixtures/sail/std.sail.json"))
  let lib ← ofD (readLibrary (some std)
    (← read "Solcore/Prove/Load/Test/fixtures/from-integer/main.sail.json"))
  unless lib.leftOut.isEmpty do throw (IO.userError "a body was left out")
  let p := pre.ownProgram.extend std.ownProgram |>.extend lib.ownProgram
  let cases : List (String × Int × String) := [
    ("convWord", 5, "word 5"),
    ("convWord", -1, s!"word {2 ^ 256 - 1}"),
    ("convU256", 7, "one word 7"),
    ("convEven", 9, "one word 18"),
    ("anyWord", 11, "word 11"),
    ("anyU256", 12, "one word 12"),
    ("anyEven", 13, "one word 26"),
    ("convU256", -1, "halts"),
    ("anyU256", 2 ^ 256, "halts")]
  for (name, x, expected) in cases do
    let result := observed p lib s!"main:main.{name}" x
    unless result == expected do
      throw (IO.userError s!"{name} {x}: {result}, expected {expected}")

#eval check

/-- The builtin conversion at `uint8`: inside its range the integer's word, outside no value. -/
example : integerConversion? (TypeSystem.Ty.fixed ⟨false, .w8⟩) 255 =
    some (.word (Core.Word.ofIntModulo 255)) := rfl
example : integerConversion? (TypeSystem.Ty.fixed ⟨false, .w8⟩) 256 = none := rfl
example : integerConversion? (TypeSystem.Ty.fixed ⟨true, .w8⟩) (-129) = none := rfl

end Solcore.Prove.Load.Test.FromInteger
