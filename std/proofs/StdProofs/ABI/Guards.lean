import StdProofs.UnitDispatch
import StdProofs.Derive
import StdProofs.Conversion

/-! The guards before a static ABI callback. Errors preserve the exact selector scratch write.
`revertWithError` and `require` are `Conversion`'s (`revertWithError_law`, `require_law`); a
selector's revert data and state here are `Conversion`'s `errorBytes` and `errorState`. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (nominalWord)

solcore_prepare Sol.Std.opcodes.callvalue.definition as OpCallvalue
solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<NonPayable>».checkCallvalue.definition as Nonpayable
solcore_prepare Sol.Std.std.checkReaderRange.definition as ReaderRange

abbrev selectorBytes (k : Word) : Evm.Bytes := errorBytes k
abbrev selectorState (k : Word) (s : Evm.State) : Evm.State := errorState k s

abbrev selectorFault (k : Word) : Except Stop Value := .error (.fault (.halted (.revert (selectorBytes k))))
abbrev nonpayableSelector := Word.ofNatModulo 0xb5988ea3
abbrev truncatedSelector := Word.ofNatModulo 0x08638556
abbrev dirtyAddressSelector := Word.ofNatModulo 0x7cc04fa7

theorem nonpayableSelector_bytes : selectorBytes nonpayableSelector = [0xb5, 0x98, 0x8e, 0xa3] := by decide +kernel
theorem truncatedSelector_bytes : selectorBytes truncatedSelector = [0x08, 0x63, 0x85, 0x56] := by decide +kernel
theorem dirtyAddressSelector_bytes : selectorBytes dirtyAddressSelector = [0x7c, 0xc0, 0x4f, 0xa7] := by decide +kernel

theorem range_iff (ptr last count : Word) :
    ptr.val + count.val ≤ last.val ↔ ptr ≤ last ∧ count ≤ last.sub ptr := by
  by_cases order : ptr ≤ last
  · have sub : (last.sub ptr).val = last.val - ptr.val := Fin.sub_val_of_le order
    change _ ↔ ptr ≤ last ∧ count.val ≤ (last.sub ptr).val
    simp only [sub, order, true_and]
    have := Fin.le_def.mp order
    omega
  · have outside : ¬ ptr.val ≤ last.val := order
    simp [order, show ¬ ptr.val + count.val ≤ last.val by omega]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem callvalue_law (h : Heap) : CallOutcome (applyFunction p OpCallvalue.instantiation [] []) h
    (.ok (.word (Evm.callvalue h.evm))) h.evm := by solcore_opcode OpCallvalue fuel 0

omit ext in
theorem error_constructed (k : Word) : Value.constructed
    ⟨⟨Sol.Std.std.Error.id, 0⟩, [], [.constructor (.builtin .word)], .constructor (.declaration Sol.Std.std.Error.id)⟩
    [.word k] = nominalWord Sol.Std.std.Error.id k := rfl

@[solcore_law] theorem nonpayable_zero (proxy : Value) (h : Heap) (zero : Evm.callvalue h.evm = Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Nonpayable [zero, guardedResult, guardedState]

@[solcore_law] theorem nonpayable_revert (proxy : Value) (h : Heap) (paid : Evm.callvalue h.evm ≠ Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h
      (selectorFault nonpayableSelector) (selectorState nonpayableSelector h.evm) := by
  solcore_run Nonpayable [paid, guardedResult, guardedState]

@[solcore_law] theorem checkReaderRange_law (ptr last count : Word) (h : Heap) (fits : ptr.val + count.val ≤ last.val) :
    CallOutcome (applyFunction p ReaderRange.instantiation [] [.word ptr, .word last, .word count]) h
      (.ok .unit) h.evm := by
  obtain ⟨a,b⟩ := (range_iff ..).mp fits
  solcore_run ReaderRange [a, b, guardedResult, guardedState]

@[solcore_law] theorem checkReaderRange_truncated (ptr last count : Word) (h : Heap) (short : last.val < ptr.val + count.val) :
    CallOutcome (applyFunction p ReaderRange.instantiation [] [.word ptr, .word last, .word count]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  by_cases first : ptr ≤ last
  · have second : ¬ count ≤ last.sub ptr := fun x => (Nat.not_le_of_lt short) ((range_iff ..).mpr ⟨first,x⟩)
    solcore_run ReaderRange [first, second, guardedResult, guardedState]
  · solcore_run ReaderRange [first, guardedResult, guardedState]

end Solcore.Prove.StdLaws

