import Solcore.Prove.Tactic.Test.Library

/-! A match exhaustive by its labels, on the tactic tests' std.

`fixtures/exhaustive/label.sol` is solcore-rs `tests/e2e/exhaustive-label-patterns/main.sol`
(2788082d) on this std, module `label` of the library `exhaustive`; `fixtures/exhaustive.sol`
only imports it. The e2e contract's `bit`, `maybe` and `pair` are free functions over a word,
since this std has no `uint256` or dispatch, and a contract whose `main` calls all three reaches
every match, so the compiler checked each.

- `bitLabel`'s `case 0` and `case 1` at `Bit`, `maybeLabel`'s `Maybe.Nothing`, `Maybe.Just(0)`
  and `Maybe.Just(1)`, and `pairLabel`'s `(0, _)`, `(1, true)` and `(1, false)` have no default:
  `Bit`'s `fromInteger` takes `0` to `Bit.Zero` and `1` to `Bit.One`, so the arms cover the type.
  The loader leaves none of them out, and each arm is selected below.
- The e2e test's nine calls run to its expected values: `bit_zero` to `pair_oneFalse`.

Two spellings matter for a callee's law (`toBit_zero`, the values below):

- The run rewrites a call's argument `Word.ofNatModulo 0` to `Word.zero`, so a law at the
  argument `0` is stated at `Word.zero`; one at `Word.ofNatModulo 0` does not fire.
- A value the body builds (`Maybe.Nothing`) is a `Value.constructed` term, so the values are
  macros: a law stated through a definition of the value does not fire on it.

To regenerate, run a compiler that counts labels for exhaustiveness (solcore-rs 2788082d or
later) in `fixtures/`: `solcore --std-root base --lib exhaustive=exhaustive --emit-sail -o OUT
exhaustive.sol`; copy `OUT/exhaustive.sail.json` to `exhaustive.sail.json` and update the hash
below. -/

solcore_load_project Sol.TestExhaustive from "fixtures/exhaustive.sail.json"
  hash "ac9662b0f6919e36a086ef2d664c6390d691ff9a1e9c29b8f59ade6bb38c76ea"

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Sol.TestExhaustive

namespace Solcore.Prove.Tactic.Test.Exhaustive
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestExhaustive.label.toBit.definition as ToBit
solcore_prepare Sol.TestExhaustive.label.bitLabel.definition as BitLabel
solcore_prepare Sol.TestExhaustive.label.maybeLabel.definition as MaybeLabel
solcore_prepare Sol.TestExhaustive.label.pairLabel.definition as PairLabel
solcore_prepare Sol.TestExhaustive.label.subWord.definition as SubWord
solcore_prepare Sol.TestExhaustive.label.bit.definition as Bit
solcore_prepare Sol.TestExhaustive.label.maybe.definition as Maybe
solcore_prepare Sol.TestExhaustive.label.pair.definition as Pair

/-- `Bit.Zero` is constructor 0 and `Bit.One` constructor 1. Values are macros, not
definitions, so that a law's argument is the value a body builds, in the run's spelling. -/
local macro "bitValue " i:term:max : term => `(Value.constructed
  ⟨⟨Sol.TestExhaustive.label.Bit.id, $i⟩, [], [],
    TypeSystem.Ty.nominal Sol.TestExhaustive.label.Bit.id []⟩ [])

local macro "nothingValue" : term => `(Value.constructed
  ⟨⟨Sol.TestExhaustive.label.Maybe.id, 0⟩, [], [],
    TypeSystem.Ty.nominal Sol.TestExhaustive.label.Maybe.id []⟩ [])

local macro "justValue " b:term:max : term => `(Value.constructed
  ⟨⟨Sol.TestExhaustive.label.Maybe.id, 1⟩, [],
    [TypeSystem.Ty.nominal Sol.TestExhaustive.label.Bit.id []],
    TypeSystem.Ty.nominal Sol.TestExhaustive.label.Maybe.id []⟩ [$b])

section
open Tactic
variable {p : Program} (ext : Sol.TestExhaustive.program.Extends p)
include ext

theorem bitLabel_zero (h : Heap) :
    CallOutcome (applyFunction p BitLabel.instantiation [] [bitValue 0]) h
      (.ok (.word (Word.ofNatModulo 10))) h.evm := by
  solcore_run BitLabel

theorem bitLabel_one (h : Heap) :
    CallOutcome (applyFunction p BitLabel.instantiation [] [bitValue 1]) h
      (.ok (.word (Word.ofNatModulo 11))) h.evm := by
  solcore_run BitLabel

theorem maybeLabel_nothing (h : Heap) :
    CallOutcome (applyFunction p MaybeLabel.instantiation [] [nothingValue]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run MaybeLabel

theorem maybeLabel_justZero (h : Heap) :
    CallOutcome (applyFunction p MaybeLabel.instantiation [] [justValue (bitValue 0)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run MaybeLabel

theorem maybeLabel_justOne (h : Heap) :
    CallOutcome (applyFunction p MaybeLabel.instantiation [] [justValue (bitValue 1)]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run MaybeLabel

theorem pairLabel_zero (flag : Bool) (h : Heap) :
    CallOutcome (applyFunction p PairLabel.instantiation [] [bitValue 0, .bool flag]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run PairLabel

theorem pairLabel_oneTrue (h : Heap) :
    CallOutcome (applyFunction p PairLabel.instantiation [] [bitValue 1, .bool true]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run PairLabel

theorem pairLabel_oneFalse (h : Heap) :
    CallOutcome (applyFunction p PairLabel.instantiation [] [bitValue 1, .bool false]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run PairLabel

/-- At the argument `0`, stated at `Word.zero`: the run's spelling of `Word.ofNatModulo 0`. -/
theorem toBit_zero (h : Heap) :
    CallOutcome (applyFunction p ToBit.instantiation [] [.word Word.zero]) h
      (.ok (bitValue 0)) h.evm := by
  solcore_run ToBit

theorem toBit_one (h : Heap) :
    CallOutcome (applyFunction p ToBit.instantiation [] [.word (Word.ofNatModulo 1)]) h
      (.ok (bitValue 1)) h.evm := by
  solcore_run ToBit


theorem toBit_five (h : Heap) :
    CallOutcome (applyFunction p ToBit.instantiation [] [.word (Word.ofNatModulo 5)]) h
      (.ok (bitValue 1)) h.evm := by
  solcore_run ToBit

theorem subWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SubWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.sub a b h.evm))) h.evm := by
  solcore_opcode SubWord fuel 0

/-! The e2e test's nine calls, by the contract's three functions: `bit(0)` is 10, `bit(1)` and
`bit(5)` are 11, `maybe(n)` is `n` for 0 to 2, and `pair` gives 1, 2 and 3. -/

theorem bit_zero (h : Heap) :
    CallOutcome (applyFunction p Bit.instantiation [] [.word (Word.ofNatModulo 0)]) h
      (.ok (.word (Word.ofNatModulo 10))) h.evm := by
  solcore_run Bit [toBit_zero ext, bitLabel_zero ext]

theorem bit_one (h : Heap) :
    CallOutcome (applyFunction p Bit.instantiation [] [.word (Word.ofNatModulo 1)]) h
      (.ok (.word (Word.ofNatModulo 11))) h.evm := by
  solcore_run Bit [toBit_one ext, bitLabel_one ext]

theorem bit_five (h : Heap) :
    CallOutcome (applyFunction p Bit.instantiation [] [.word (Word.ofNatModulo 5)]) h
      (.ok (.word (Word.ofNatModulo 11))) h.evm := by
  solcore_run Bit [toBit_five ext, bitLabel_one ext]

theorem maybe_zero (h : Heap) :
    CallOutcome (applyFunction p Maybe.instantiation [] [.word (Word.ofNatModulo 0)]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run Maybe [maybeLabel_nothing ext]

theorem maybe_one (h : Heap) :
    CallOutcome (applyFunction p Maybe.instantiation [] [.word (Word.ofNatModulo 1)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  have sub (s : Evm.State) : Evm.sub (Word.ofNatModulo 1) (Word.ofNatModulo 1) s =
      Word.ofNatModulo 0 := rfl
  solcore_run Maybe [subWord_law ext, sub, toBit_zero ext, maybeLabel_justZero ext]

theorem maybe_two (h : Heap) :
    CallOutcome (applyFunction p Maybe.instantiation [] [.word (Word.ofNatModulo 2)]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  have sub (s : Evm.State) : Evm.sub (Word.ofNatModulo 2) (Word.ofNatModulo 1) s =
      Word.ofNatModulo 1 := rfl
  solcore_run Maybe [subWord_law ext, sub, toBit_one ext, maybeLabel_justOne ext]

theorem pair_zeroFalse (h : Heap) :
    CallOutcome (applyFunction p Pair.instantiation [] [.word (Word.ofNatModulo 0), .bool false]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run Pair [toBit_zero ext, pairLabel_zero ext]

theorem pair_oneTrue (h : Heap) :
    CallOutcome (applyFunction p Pair.instantiation [] [.word (Word.ofNatModulo 1), .bool true]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run Pair [toBit_one ext, pairLabel_oneTrue ext]

theorem pair_oneFalse (h : Heap) :
    CallOutcome (applyFunction p Pair.instantiation [] [.word (Word.ofNatModulo 1), .bool false]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run Pair [toBit_one ext, pairLabel_oneFalse ext]

end

#solcore_check_axioms bitLabel_zero bitLabel_one maybeLabel_nothing maybeLabel_justZero
  maybeLabel_justOne pairLabel_zero pairLabel_oneTrue pairLabel_oneFalse
  toBit_zero toBit_one toBit_five subWord_law bit_zero bit_one bit_five
  maybe_zero maybe_one maybe_two pair_zeroFalse pair_oneTrue pair_oneFalse

end Solcore.Prove.Tactic.Test.Exhaustive
