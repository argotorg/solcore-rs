import Solcore.Prove.Load
import Solcore.Prove.Eval

/-! `Int.fromInteger` at `word`, at `uint256`, at a program's type and at a type parameter. The
fixture (`fixtures/from-integer`, written by the pinned compiler from the `.sol` beside it against
the std of `fixtures/std.sail.json`) calls it in `convWord`, `convU256`, `convEven` and in
`convAny<t>`, which `anyWord`, `anyU256` and `anyEven` call at the three types. Each takes its
integer as a `comptime` parameter. solcore-rs gives the integer's word at `word`, `uint256`'s
`fromInteger` wraps it in `uint256`, and `Even`'s doubles it. At `uint256`, an integer outside its
range reaches std's `panic(0x11)`: solcore-rs refuses such a `comptime` call when it compiles, and
the evaluator gives the halt. At a builtin fixed-width type, which no document reaches through
`Int.fromInteger`, the conversion of an integer outside the range gives no value. -/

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
  let std ← ofD (readLibrary (some pre) (← read "Solcore/Prove/Load/Test/fixtures/std.sail.json"))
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
