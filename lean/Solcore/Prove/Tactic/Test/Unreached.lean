import Solcore.Prove.Tactic.Test.Library

/-! A label match that is not exhaustive, in a function no contract reaches.

`fixtures/unreached/m.sol` is `fixtures/exhaustive/label.sol` with one more function, `onlyZero`,
whose match at `Bit` has `case 0` alone, and a contract that does not call it. The compiler checks
a label match only where it reaches it, so it writes `onlyZero` into the document. The loader
counts a label match's evaluated arms with the frontend's coverage decision: `case 0` is
`Bit.Zero` and leaves `Bit.One` uncovered, so `onlyZero`'s body is left out. Every other body
loads, the label matches that cover `Bit` among them.

To regenerate, run the pinned compiler in `fixtures/`:
`solcore --std-root base --lib unreached=unreached --emit-sail -o OUT unreached.sol`; copy
`OUT/unreached.sail.json` to `unreached.sail.json` and update the hash below. -/

solcore_load_project Sol.TestUnreached from "fixtures/unreached.sail.json"
  hash "2331c3ffcea535cff9d1f227819d0c68bcbc95812319d0a72c74b9d237e17565"

/-- info: body unreached:m.onlyZero: match 1: its arms, with their labels evaluated, do not cover unreached:m.Bit -/
#guard_msgs in
#solcore_left_out Sol.TestUnreached

namespace Solcore.Prove.Tactic.Test.Unreached
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestUnreached.m.bitLabel.definition as BitLabel
solcore_prepare Sol.TestUnreached.m.maybeLabel.definition as MaybeLabel
solcore_prepare Sol.TestUnreached.m.pairLabel.definition as PairLabel

end Solcore.Prove.Tactic.Test.Unreached
