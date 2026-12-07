import Solcore.Prove.Std.Laws.UnitDispatch
import Solcore.Prove.Std.Laws.Derive

/-! The guards before a static ABI callback. Errors preserve the exact selector scratch write. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.opcodes.callvalue.definition as CallValue
solcore_prepare Sol.Std.std.revertWithError.definition as RevertError
solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<NonPayable>».checkCallvalue.definition as Nonpayable
solcore_prepare Sol.Std.std.checkReaderRange.definition as ReaderRange

def selectorBytes (k : Word) : Evm.Bytes := (Evm.wordBytes k).drop 28
def selectorState (k : Word) (s : Evm.State) : Evm.State :=
  {s with memory := Evm.writeWord s.memory 0 k, memorySize := max s.memorySize 32}

abbrev selectorFault (k : Word) : Except Stop Value := .error (.fault (.halted (.revert (selectorBytes k))))
abbrev nonpayableSelector := Word.ofNatModulo 0xb5988ea3
abbrev truncatedSelector := Word.ofNatModulo 0x08638556
abbrev dirtyAddressSelector := Word.ofNatModulo 0x7cc04fa7

theorem nonpayableSelector_bytes : selectorBytes nonpayableSelector = [0xb5, 0x98, 0x8e, 0xa3] := by decide +kernel
theorem truncatedSelector_bytes : selectorBytes truncatedSelector = [0x08, 0x63, 0x85, 0x56] := by decide +kernel
theorem dirtyAddressSelector_bytes : selectorBytes dirtyAddressSelector = [0x7c, 0xc0, 0x4f, 0xa7] := by decide +kernel

private theorem selectorRead (m : Nat → Evm.Byte) (k : Word) :
    Evm.readBytes (Evm.writeWord m 0 k) 28 4 = selectorBytes k := by
  apply List.ext_getElem
  · simp [selectorBytes]
  · intro i hi _
    have bound : i < 4 := by simpa using hi
    simp [selectorBytes, Evm.readBytes, Evm.writeWord, Evm.writeBytes, show 28 + i < 32 by omega]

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

@[solcore_law] theorem callvalue_law (h : Heap) : CallOutcome (applyFunction p CallValue.instantiation [] []) h
    (.ok (.word (Evm.callvalue h.evm))) h.evm := by solcore_opcode CallValue at 0

@[solcore_law] theorem revertSelectorSlice_law (h : Heap) :
    CallOutcome (applyFunction p RevertOp.instantiation [] [.word (Word.ofNatModulo 28), .word (Word.ofNatModulo 4)]) h
      (.error (.fault (.halted (.revert (Evm.readBytes h.evm.memory 28 4))))) {h.evm with memorySize := max h.evm.memorySize 32} := by
  apply OpcodeLaw.revertOp ext
  rfl

@[solcore_law] theorem revertWithError_law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p RevertError.instantiation [] [wrapped Sol.Std.std.Error.id k]) h
      (selectorFault k) (selectorState k h.evm) := by
  solcore_run RevertError [wrapped, selectorRead, selectorState, selectorFault, Nat.max_assoc]

@[solcore_law] theorem requireFalse_law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p RequireCall.instantiation [] [.bool false, wrapped Sol.Std.std.Error.id k]) h
      (selectorFault k) (selectorState k h.evm) := by solcore_run RequireCall

omit ext in
theorem error_constructed (k : Word) : Value.constructed
    ⟨⟨Sol.Std.std.Error.id, 0⟩, [], [.constructor (.builtin .word)], .constructor (.declaration Sol.Std.std.Error.id)⟩
    [.word k] = wrapped Sol.Std.std.Error.id k := rfl

@[solcore_law] theorem nonpayable_zero (proxy : Value) (h : Heap) (zero : Evm.callvalue h.evm = Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Nonpayable [zero]

@[solcore_law] theorem nonpayable_revert (proxy : Value) (h : Heap) (paid : Evm.callvalue h.evm ≠ Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h
      (selectorFault nonpayableSelector) (selectorState nonpayableSelector h.evm) := by
  solcore_run Nonpayable [paid, error_constructed]

@[solcore_law] theorem checkReaderRange_law (ptr last count : Word) (h : Heap) (fits : ptr.val + count.val ≤ last.val) :
    CallOutcome (applyFunction p ReaderRange.instantiation [] [.word ptr, .word last, .word count]) h
      (.ok .unit) h.evm := by
  obtain ⟨a,b⟩ := (range_iff ..).mp fits
  solcore_run ReaderRange [a, b]

@[solcore_law] theorem checkReaderRange_truncated (ptr last count : Word) (h : Heap) (short : last.val < ptr.val + count.val) :
    CallOutcome (applyFunction p ReaderRange.instantiation [] [.word ptr, .word last, .word count]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  by_cases first : ptr ≤ last
  · have second : ¬ count ≤ last.sub ptr := fun x => (Nat.not_le_of_lt short) ((range_iff ..).mpr ⟨first,x⟩)
    solcore_run ReaderRange [first, second, error_constructed]
  · solcore_run ReaderRange [first, error_constructed]

end Solcore.Prove.StdLaws

