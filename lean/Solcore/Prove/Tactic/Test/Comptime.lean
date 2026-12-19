import Solcore.Prove.Tactic.Test.Library

/-! Literals at program types and their compile-time constants, on the tactic tests' std.

`fixtures/comptime/constant.sol` is the source, module `constant` of the library `comptime`;
`fixtures/comptime.sol` only imports it. A literal or a label at a closed program type is the
value its type's `fromInteger` gives at compile time: the loader runs that `fromInteger` once, in
`Dynamic.comptimeProgram`, and the literal holds the value as its constant. So:

- `Pure`'s `fromInteger` runs `w := add(w, 1)` in assembly: `pureLiteral` returns `6` and
  `pureLabel` matches `Pure(6)`.
- `Sload`'s reads storage, `Loop`'s runs a source loop and `YulLet`'s declares an assembly
  variable. The Rust compiler evaluates none of these at compile time, so the loader leaves out
  each body with such a literal or label, naming the literal and what its `fromInteger` does.
- `orNine`'s `9` is at its type parameter: no constant, so it runs `fromInteger` at run time
  through the caller's dictionary, here `int8`'s.

To regenerate, run the Rust compiler in `fixtures/`:
`solcore --std-root base --lib comptime=comptime --emit-sail -o OUT comptime.sol`; copy
`OUT/comptime.sail.json` to `comptime.sail.json` and update the hash below. -/

solcore_load_project Sol.TestComptime from "fixtures/comptime.sail.json"
  hash "df65bf885ab2effc9fef81e2b1690cfa8ff0300464e950ad47e15826ebfb353b"

/--
info: body comptime:constant.sloadLiteral: the literal 1 at comptime:constant.Sload: its fromInteger is not evaluated at compile time: sload
body comptime:constant.sloadLabel: the label 1 at comptime:constant.Sload: its fromInteger is not evaluated at compile time: sload
body comptime:constant.loopLiteral: the literal 1 at comptime:constant.Loop: its fromInteger is not evaluated at compile time: a loop
body comptime:constant.loopLabel: the label 1 at comptime:constant.Loop: its fromInteger is not evaluated at compile time: a loop
body comptime:constant.yulLetLiteral: the literal 1 at comptime:constant.YulLet: its fromInteger is not evaluated at compile time: assembly let
-/
#guard_msgs in
#solcore_left_out Sol.TestComptime

namespace Solcore.Prove.Tactic.Test.Comptime
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false in
local notation "int8Ty" => TypeSystem.Ty.nominal Sol.TestStd.std.int8.id []
local notation "int8Dict" => implEvidence Sol.TestStd.std.«impl#Int<int8>».signature [] []

set_option quotPrecheck false in
/-- `Pure(w)`. -/
local notation "pureValue " w:max => Value.constructed ⟨⟨Sol.TestComptime.constant.Pure.id, 0⟩,
  [], [.word], TypeSystem.Ty.nominal Sol.TestComptime.constant.Pure.id []⟩ [Value.word w]

solcore_prepare Sol.TestComptime.constant.pureLiteral.definition as PureLiteral
solcore_prepare Sol.TestComptime.constant.pureLabel.definition as PureLabel
solcore_prepare Sol.TestComptime.constant.orNine.definition as OrNine at [int8Ty]
  with evidenceDictionary [int8Dict]

section
open Tactic
variable {p : Program} (ext : Sol.TestComptime.program.Extends p)
include ext

theorem pureLiteral_law (h : Heap) :
    CallOutcome (applyFunction p PureLiteral.instantiation [] []) h
      (.ok (.word (Word.ofNatModulo 6))) h.evm := by
  solcore_run PureLiteral

theorem pureLabel_hit (h : Heap) :
    CallOutcome (applyFunction p PureLabel.instantiation [] [pureValue (Word.ofNatModulo 6)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run PureLabel

theorem pureLabel_miss (h : Heap) :
    CallOutcome (applyFunction p PureLabel.instantiation [] [pureValue (Word.ofNatModulo 5)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run PureLabel

theorem orNine_nine (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OrNine.instantiation OrNine.evidence
        [.bool false, nominalWord Sol.TestStd.std.int8.id a]) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo 9))) h.evm := by
  solcore_run OrNine

end

#solcore_check_axioms pureLiteral_law pureLabel_hit pureLabel_miss orNine_nine

end Solcore.Prove.Tactic.Test.Comptime
