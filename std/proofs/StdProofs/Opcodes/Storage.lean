import StdProofs.Opcodes.Pure

/-! The storage wrappers of `std.opcodes`: `sload` reads the running account's storage and `sstore`
writes it, by `solcore_opcode`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.sload.definition as Sload
solcore_prepare Sol.Std.opcodes.sstore.definition as Sstore

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sload (k : Word) (h : Heap) :
    CallOutcome (applyFunction p Sload.instantiation [] [.word k]) h
      (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_opcode Sload fuel 0 [Evm.sload]

@[solcore_law] theorem sstore (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_opcode Sstore fuel 0

end OpcodeLaw

end Solcore.Prove.StdLaws
