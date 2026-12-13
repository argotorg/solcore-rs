import StdProofs
import Sol.Main

/-! Lane N2's laws in use: the signed opcodes, std's checked signed arithmetic and
`std.unchecked`; and `std.signed`'s laws at `int16` and `int64`: std's generic `gt` runs on
`int16`'s, and a few laws read at literal words (an overflowing sum, an arithmetic shift of a
negative word, a dirty word in storage); a shift by a `uint8` amount, and decoding from memory. -/

namespace Solcore.Prove.StdProofsTest.TSigned
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (implEvidence evidenceDictionary)
open UnitABI (grow)

set_option quotPrecheck false
local notation "I16" => TypeSystem.Ty.nominal Sol.Std.signed.int16.id []
local notation "i64Ty" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.signed.int64.id)
local notation "eqI16" => implEvidence Sol.Std.signed.«impl#Eq<int16>».signature [] []
local notation "ordI16" => implEvidence Sol.Std.signed.«impl#Ord<int16>».signature [] [eqI16]

-- std's generic `gt` runs on `int16`'s `Ord` law: signed order on the words' integers.
solcore_derive Sol.Std.std.gt.definition as GtI16 at [I16] with evidenceDictionary [ordI16, eqI16]
  | (a b : Word) => [i16Value a, i16Value b] yields (.ok (.bool (decide (signedInt b < signedInt a)))) leaving id

/-- The word of `-128`, the least `int8`. -/
private def m128 : Word := Word.ofNatModulo (2 ^ 256 - 128)

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- `slt(-1, 0)` is 1: the maximum word holds -1.
example (h : Heap) :
    CallOutcome (applyFunction p OpSlt.instantiation [] [.word Word.maximum, .word Word.zero]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  have run := slt_op ext Word.maximum Word.zero h
  have lt : signedInt Word.maximum < signedInt Word.zero := by decide
  simpa [lt, flagWord] using run

-- `sAddChecked(100, 27, -128, 127)` is 127, and `sAddChecked(100, 28, -128, 127)` reverts.
example (h : Heap) :
    CallOutcome (applyFunction p SAddChecked.instantiation []
      [.word (Word.ofNatModulo 100), .word (Word.ofNatModulo 27), .word m128, .word (Word.ofNatModulo 127)]) h
      (.ok (.word (Word.ofNatModulo 127))) h.evm := by
  have run := sAddChecked_law ext (Word.ofNatModulo 100) (Word.ofNatModulo 27) m128 (Word.ofNatModulo 127) h
  have fits : SAddFits (Word.ofNatModulo 100) (Word.ofNatModulo 27) m128 (Word.ofNatModulo 127) := by decide
  have sum : (Word.ofNatModulo 100).add (Word.ofNatModulo 27) = Word.ofNatModulo 127 := by decide
  simpa [StdLaws.checkedResult, checkedState, fits, sum] using run

example (h : Heap) :
    CallOutcome (applyFunction p SAddChecked.instantiation []
      [.word (Word.ofNatModulo 100), .word (Word.ofNatModulo 28), .word m128, .word (Word.ofNatModulo 127)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sAddChecked_law ext (Word.ofNatModulo 100) (Word.ofNatModulo 28) m128 (Word.ofNatModulo 127) h
  have over : ¬ SAddFits (Word.ofNatModulo 100) (Word.ofNatModulo 28) m128 (Word.ofNatModulo 127) := by decide
  simpa [StdLaws.checkedResult, checkedState, over] using run

-- `sSubChecked(-128, 1, -128, 127)` reverts: -129 is below the bound.
example (h : Heap) :
    CallOutcome (applyFunction p SSubChecked.instantiation []
      [.word m128, .word (Word.ofNatModulo 1), .word m128, .word (Word.ofNatModulo 127)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sSubChecked_law ext m128 (Word.ofNatModulo 1) m128 (Word.ofNatModulo 127) h
  have under : ¬ SSubFits m128 (Word.ofNatModulo 1) m128 (Word.ofNatModulo 127) := by decide
  simpa [StdLaws.checkedResult, checkedState, under] using run

-- `sDivChecked(-128, -1, -128)` reverts with `Panic(0x11)`.
example (h : Heap) :
    CallOutcome (applyFunction p SDivChecked.instantiation [] [.word m128, .word Word.maximum, .word m128]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := sDivChecked_law ext m128 Word.maximum m128 h
  have nonzero : Word.maximum ≠ Word.zero := by decide
  have over : ¬ SDivFits m128 Word.maximum m128 := fun fits => fits ⟨rfl, rfl⟩
  simpa [sdivResult, sdivState, StdLaws.checkedResult, checkedState, nonzero, over] using run

-- Unchecked `word` addition wraps: the maximum word plus 1 is 0.
example (h : Heap) :
    CallOutcome (invokeBody p (UncheckedAddWord.body p) [] [.word Word.maximum, .word (Word.ofNatModulo 1)]) h
      (.ok (.word Word.zero)) h.evm := by
  have run := uncheckedAddWord_law ext Word.maximum (Word.ofNatModulo 1) h
  rwa [show Word.maximum.add (Word.ofNatModulo 1) = Word.zero by decide] at run

-- Unchecked `int256` division by zero still reverts with `Panic(0x12)`.
example (a : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedDivInt256.body p) [] [int256Value a, int256Value Word.zero]) h
      (.error (.fault (.halted (.revert (panicBytes divisionCode))))) (panicState divisionCode h.evm) := by
  have run := uncheckedDivInt256_law ext a Word.zero h
  simpa [divCheckedResult, divCheckedState] using run

-- `int16`'s `+`: `32767 + 1` does not fit and reverts with `Panic(0x11)`.
example (h : Heap) :
    CallOutcome (invokeBody p (I16Add.body p) [] [i16Value (Word.ofNatModulo 32767), i16Value (Word.ofNatModulo 1)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := I16Add.law ext (Word.ofNatModulo 32767) (Word.ofNatModulo 1) h
  have over : ¬ SAddFits (Word.ofNatModulo 32767) (Word.ofNatModulo 1) (signedMin 16) (signedMax 16) := by
    decide
  simpa [StdLaws.checkedResult, checkedState, over] using run

-- `int64`'s `>>` is arithmetic: `-8 >> 1` is `-4`.
example (h : Heap) :
    CallOutcome (invokeBody p (I64ShrWord.body p) I64ShrWord.evidence
      [i64Value (Word.ofNatModulo (2 ^ 256 - 8)), .word (Word.ofNatModulo 1)]) h
      (.ok (i64Value (Word.ofNatModulo (2 ^ 256 - 4)))) h.evm := by
  have run := I64ShrWord.law ext (Word.ofNatModulo (2 ^ 256 - 8)) (Word.ofNatModulo 1) h
  rwa [show (Word.ofNatModulo (2 ^ 256 - 8)).shiftArithmeticRight (Word.ofNatModulo 1)
    = Word.ofNatModulo (2 ^ 256 - 4) by decide] at run

-- `int64`'s load reverts with `DirtyHigherBitsForInteger()` on a slot holding `2^63`, which is
-- not its own sign extension from 64 bits.
example (k : Word) (h : Heap) (slot : h.evm.storage k = Word.ofNatModulo (2 ^ 63)) :
    CallOutcome (invokeBody p (I64Load.body p) [] [storedAt i64Ty k]) h
      (.error (.fault (.halted (.revert (errorBytes dirtyInteger))))) (errorState dirtyInteger h.evm) := by
  have run := I64Load.law ext k h
  have dirty : ¬ I64Clean (Word.ofNatModulo (2 ^ 63)) := by decide
  simpa [guardedResult, guardedState, slot, dirty] using run

-- `int16`'s `<<` by a `uint8` amount: `1 << 15` leaves the sign bit set, so the result is `-32768`.
example (h : Heap) :
    CallOutcome (invokeBody p (I16ShlU8.body p) I16ShlU8.evidence
      [i16Value (Word.ofNatModulo 1), u8Value (Word.ofNatModulo 15)]) h
      (.ok (i16Value (Word.ofNatModulo (2 ^ 256 - 2 ^ 15)))) h.evm := by
  have run := I16ShlU8.law ext (Word.ofNatModulo 1) (Word.ofNatModulo 15) h
  rwa [show (Word.ofNatModulo 1).signExtend ((Word.ofNatModulo 1).shiftLeft (Word.ofNatModulo 15))
    = Word.ofNatModulo (2 ^ 256 - 2 ^ 15) by decide] at run

-- `uint16` decoded from memory: a clean word in reach is the value, and memory grows to it.
example (ptr last off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ last.val)
    (word : Evm.readWord h.evm.memory (ptr.val + off.val) = Word.ofNatModulo 300) :
    CallOutcome (invokeBody p (U16DecodeMemory.body p) U16DecodeMemory.evidence
      [memoryDecoderValue (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.unsigned.uint16.id))
        ptr last, .word off]) h
      (.ok (u16Value (Word.ofNatModulo 300))) (grow h.evm (ptr.val + off.val + 32)) := by
  have run := u16DecodeMemory_law ext ptr last off h bound
  have clean : decide (U16Clean (Word.ofNatModulo 300)) = true := by decide
  rw [word] at run
  simpa only [guardedResult, guardedState, clean, ↓reduceIte] using run

-- `int64` decoded from memory: `2^63` is not its own sign extension and reverts.
example (ptr last off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ last.val)
    (word : Evm.readWord h.evm.memory (ptr.val + off.val) = Word.ofNatModulo (2 ^ 63)) :
    CallOutcome (invokeBody p (I64DecodeMemory.body p) I64DecodeMemory.evidence
      [memoryDecoderValue i64Ty ptr last, .word off]) h
      (.error (.fault (.halted (.revert (errorBytes dirtyInteger)))))
      (errorState dirtyInteger (grow h.evm (ptr.val + off.val + 32))) := by
  have run := i64DecodeMemory_law ext ptr last off h bound
  have dirty : decide (I64Clean (Word.ofNatModulo (2 ^ 63))) = false := by decide
  rw [word] at run
  simpa only [guardedResult, guardedState, dirty, Bool.false_eq_true, ↓reduceIte] using run
end

end Solcore.Prove.StdProofsTest.TSigned
