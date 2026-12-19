import StdProofs.SignedBasics
import StdProofs.Base.Words
import StdProofs.WordHelpers
import StdProofs.UnitDispatch

/-! `std.unchecked`: wrapping `+`, `-`, `*` at `word`, `uint256` and `int256`; `/` and `%`, which
still revert with `Panic(0x12)` for a zero divisor (`nonZeroDivisor`, or `uDivChecked` and
`uModChecked` at the unsigned types). -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.unchecked.unsigned.nonZeroDivisor.definition as NonZeroDivisor
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedAdd<word>».add.definition as UncheckedAddWord
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedSub<word>».sub.definition as UncheckedSubWord
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedMul<word>».mul.definition as UncheckedMulWord
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedDiv<word>».div.definition as UncheckedDivWord
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedMod<word>».mod.definition as UncheckedModWord
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedAdd<uint256>».add.definition as UncheckedAddUint
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedSub<uint256>».sub.definition as UncheckedSubUint
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedMul<uint256>».mul.definition as UncheckedMulUint
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedDiv<uint256>».div.definition as UncheckedDivUint
solcore_prepare Sol.Std.unchecked.unsigned.«impl#UncheckedMod<uint256>».mod.definition as UncheckedModUint
solcore_prepare Sol.Std.unchecked.signed.«impl#UncheckedAdd<int256>».add.definition as UncheckedAddInt256
solcore_prepare Sol.Std.unchecked.signed.«impl#UncheckedSub<int256>».sub.definition as UncheckedSubInt256
solcore_prepare Sol.Std.unchecked.signed.«impl#UncheckedMul<int256>».mul.definition as UncheckedMulInt256
solcore_prepare Sol.Std.unchecked.signed.«impl#UncheckedDiv<int256>».div.definition as UncheckedDivInt256
solcore_prepare Sol.Std.unchecked.signed.«impl#UncheckedMod<int256>».mod.definition as UncheckedModInt256

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem nonZeroDivisor_law (b : Word) (h : Heap) :
    CallOutcome (applyFunction p NonZeroDivisor.instantiation [] [.word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word b))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;>
    solcore_run NonZeroDivisor [iszero_eq_flagWord, zero, divCheckedResult, divCheckedState, divisionCode]

@[solcore_law] theorem uncheckedAddWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedAddWord.body p) [] [.word a, .word b]) h
      (.ok (.word (a.add b))) h.evm := by
  solcore_run UncheckedAddWord

@[solcore_law] theorem uncheckedSubWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedSubWord.body p) [] [.word a, .word b]) h
      (.ok (.word (a.sub b))) h.evm := by
  solcore_run UncheckedSubWord

@[solcore_law] theorem uncheckedMulWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedMulWord.body p) [] [.word a, .word b]) h
      (.ok (.word (a.mul b))) h.evm := by
  solcore_run UncheckedMulWord

@[solcore_law] theorem uncheckedDivWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedDivWord.body p) [] [.word a, .word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word (a.udiv b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedDivWord [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uncheckedModWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedModWord.body p) [] [.word a, .word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word (a.umod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedModWord [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uncheckedAddUint_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedAddUint.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.add b))) h.evm := by
  solcore_run UncheckedAddUint

@[solcore_law] theorem uncheckedSubUint_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedSubUint.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.sub b))) h.evm := by
  solcore_run UncheckedSubUint

@[solcore_law] theorem uncheckedMulUint_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedMulUint.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.mul b))) h.evm := by
  solcore_run UncheckedMulUint

@[solcore_law] theorem uncheckedDivUint_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedDivUint.body p) [] [uintValue a, uintValue b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (uintValue (a.udiv b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedDivUint [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uncheckedModUint_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedModUint.body p) [] [uintValue a, uintValue b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (uintValue (a.umod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedModUint [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uncheckedAddInt256_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedAddInt256.body p) [] [int256Value a, int256Value b]) h
      (.ok (int256Value (a.add b))) h.evm := by
  solcore_run UncheckedAddInt256

@[solcore_law] theorem uncheckedSubInt256_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedSubInt256.body p) [] [int256Value a, int256Value b]) h
      (.ok (int256Value (a.sub b))) h.evm := by
  solcore_run UncheckedSubInt256

@[solcore_law] theorem uncheckedMulInt256_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedMulInt256.body p) [] [int256Value a, int256Value b]) h
      (.ok (int256Value (a.mul b))) h.evm := by
  solcore_run UncheckedMulInt256

@[solcore_law] theorem uncheckedDivInt256_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedDivInt256.body p) [] [int256Value a, int256Value b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (int256Value (a.sdiv b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedDivInt256 [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uncheckedModInt256_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UncheckedModInt256.body p) [] [int256Value a, int256Value b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (int256Value (a.smod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UncheckedModInt256 [divCheckedResult, divCheckedState, zero]
end
end Solcore.Prove.StdLaws
