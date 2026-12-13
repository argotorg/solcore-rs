import Solcore.Prove.Tactic.Test.Library

/-! Integer literals at a program's type, on the tactic tests' std.

`fixtures/literals/literal.sol` is the source, module `literal` of the library `literals`;
`fixtures/literals.sol` only imports it, so that the compiler writes the library's document. Its
literals are at `int8`, a type with an `Int` impl: the loader reads each as `fromIntegerLiteral`,
which runs `int8`'s `fromInteger` on the literal's integer. `seven` and `tooBig` run by one
`solcore_run` on their prepared facts, through `Library`'s laws of `int8`'s `fromInteger`: `7` is
in range, `200` reverts. `isOne` matches against the literal `1` at `int8`, a pattern the loader
still leaves out. To regenerate, run the pinned compiler in `fixtures/`:
`solcore --std-root base --lib literals=literals --emit-sail -o OUT literals.sol`; copy
`OUT/literals.sail.json` to `literals.sail.json` and update the hash below. -/

solcore_load_project Sol.TestLiteral from "fixtures/literals.sail.json"
  hash "39fc55815c6127370e537db9bbfff454eb2d1478c74504daf61c90bd89db473d"

namespace Solcore.Prove.Tactic.Test.IntegerLiterals
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestLiteral.literal.seven.definition as Seven
solcore_prepare Sol.TestLiteral.literal.tooBig.definition as TooBig

section
open Tactic
variable {p : Program} (ext : Sol.TestLiteral.program.Extends p)
include ext

theorem seven_law (h : Heap) :
    CallOutcome (applyFunction p Seven.instantiation [] []) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo 7))) h.evm := by
  solcore_run Seven

theorem tooBig_law (h : Heap) :
    CallOutcome (applyFunction p TooBig.instantiation [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run TooBig

end

/-- info: body literals:literal.isOne: a literal pattern at a type that is not builtin -/
#guard_msgs in
#solcore_left_out Sol.TestLiteral

#solcore_check_axioms seven_law tooBig_law

end Solcore.Prove.Tactic.Test.IntegerLiterals
