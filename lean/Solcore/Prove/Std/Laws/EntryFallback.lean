import Solcore.Prove.Std.Laws.UnitDispatch
import Solcore.Prove.Std.Laws.Panic

namespace Solcore.Prove.StdLaws.Entry
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

def enter (s : Evm.State) : Evm.State := UnitABI.storeAt s 64 (Word.ofNatModulo 128)

theorem entered_freePtr (s : Evm.State) : freePtr (enter s) = Word.ofNatModulo 128 :=
  Evm.readWord_writeWord ..

abbrev guardBlock : Evm.Yul.Block := .cons (.expr (.call (.opcode .mstore)
  (.cons (.lit (.word (Word.ofNatModulo 64)))
    (.cons (.call (.opcode .memoryguard) (.cons (.lit (.word (Word.ofNatModulo 128))) .nil)) .nil)))) .nil

@[solcore_eval] theorem memory_guard (f : Frame) (h : Heap) :
    (evalStatementForm f (.assembly [] guardBlock)).outcome h =
      some (.ok (f.context, .fallthrough f.environment), { h with evm := enter h.evm }) := by
  rw [Tactic.assembly_atFuel 0]
  rfl

abbrev stopBlock : Evm.Yul.Block :=
  .cons (.expr (.call (.opcode .stop) .nil)) .nil

@[solcore_eval] theorem inline_stop (f : Frame) (h : Heap) :
    (evalStatementForm f (.assembly [] stopBlock)).outcome h =
      some (.error (.fault (.halted .stop)), h) := by
  rw [Tactic.assembly_atFuel 0]
  rfl

def errorState (code : Word) (s : Evm.State) : Evm.State := UnitABI.storeAt s 0 code

solcore_data errorValue : Word → Value := fun code =>
  .constructed ⟨⟨Sol.Std.std.Error.id, 0⟩, [], [.word], TypeSystem.Ty.nominal Sol.Std.std.Error.id []⟩ [.word code]

solcore_prepare Sol.Std.std.revertWithError.definition as RevertError
solcore_prepare Sol.Std.opcodes.callvalue.definition as Callvalue
solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<NonPayable>».checkCallvalue.definition as Nonpayable
solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<Payable>».checkCallvalue.definition as Payable
solcore_prepare Sol.Std.dispatch.fallback_default_implementation.definition as DefaultFallback
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeFallback in Sol.Std.program at [.unit]

private theorem error_read (code : Word) (m : Nat → Evm.Byte) :
    Evm.readBytes (Evm.writeWord m 0 code) 28 4 = (Evm.wordBytes code).drop 28 := by
  apply List.ext_getElem
  · simp
  · intro i inside _
    have bound : i < 4 := by simpa using inside
    simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, show 28 + i < 32 by omega]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

private theorem revert_four (h : Heap) :
    CallOutcome (applyFunction p RevertOp.instantiation [] [.word (Word.ofNatModulo 28), .word (Word.ofNatModulo 4)]) h
      (.error (.fault (.halted (.revert (Evm.readBytes h.evm.memory 28 4)))))
      { h.evm with memorySize := max h.evm.memorySize 32 } := by
  apply OpcodeLaw.revertOp ext
  rfl

@[solcore_law] theorem revert_error (code : Word) (h : Heap) :
    CallOutcome (applyFunction p RevertError.instantiation [] [errorValue code]) h
      (.error (.fault (.halted (.revert ((Evm.wordBytes code).drop 28))))) (errorState code h.evm) := by
  have step := revert_four ext
  solcore_run RevertError [errorValue, errorState, UnitABI.storeAt, error_read, Nat.max_assoc]

@[solcore_law] theorem require_error (code : Word) (h : Heap) :
    CallOutcome (applyFunction p RequireCall.instantiation [] [.bool false, errorValue code]) h
      (.error (.fault (.halted (.revert ((Evm.wordBytes code).drop 28))))) (errorState code h.evm) := by
  solcore_run RequireCall

@[solcore_law] theorem callvalue_law (h : Heap) :
    CallOutcome (applyFunction p Callvalue.instantiation [] []) h (.ok (.word (Evm.callvalue h.evm))) h.evm := by
  solcore_opcode Callvalue at 0

@[solcore_law] theorem nonpayable_zero (proxy : Value) (h : Heap) (value : Evm.callvalue h.evm = Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Nonpayable [value]

@[solcore_law] theorem nonpayable_value (proxy : Value) (h : Heap) (value : Evm.callvalue h.evm ≠ Word.zero) :
    CallOutcome (invokeBody p (Nonpayable.body p) [] [proxy]) h
      (.error (.fault (.halted (.revert [0xb5, 0x98, 0x8e, 0xa3]))))
      (errorState (Word.ofNatModulo 0xb5988ea3) h.evm) := by
  have reject := require_error ext (Word.ofNatModulo 0xb5988ea3)
  simp only [errorValue, TypeSystem.Ty.word, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_nil] at reject
  solcore_run Nonpayable [value]
  decide +kernel

@[solcore_law] theorem payable_any (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Payable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Payable

@[solcore_law] theorem default_fallback (h : Heap) :
    CallOutcome (applyFunction p DefaultFallback.instantiation [] []) h
      (.error (.fault (.halted (.revert [0x49, 0x24, 0xae, 0xf0]))))
      (errorState (Word.ofNatModulo 0x4924aef0) h.evm) := by
  have revert := revert_error ext (Word.ofNatModulo 0x4924aef0)
  simp only [errorValue, TypeSystem.Ty.word, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_nil] at revert
  solcore_run DefaultFallback
  decide +kernel

end Solcore.Prove.StdLaws.Entry

