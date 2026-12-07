import Solcore.Prove.Std.Laws.ABI.Guards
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

solcore_prepare Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<Payable>».checkCallvalue.definition as Payable
solcore_prepare Sol.Std.dispatch.fallback_default_implementation.definition as DefaultFallback
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeFallback in Sol.Std.program at [.unit]

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem payable_any (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (Payable.body p) [] [proxy]) h (.ok .unit) h.evm := by
  solcore_run Payable

@[solcore_law] theorem default_fallback (h : Heap) :
    CallOutcome (applyFunction p DefaultFallback.instantiation [] []) h
      (.error (.fault (.halted (.revert [0x49, 0x24, 0xae, 0xf0]))))
      (selectorState (Word.ofNatModulo 0x4924aef0) h.evm) := by
  solcore_run DefaultFallback [error_constructed]
  decide +kernel

end Solcore.Prove.StdLaws.Entry
