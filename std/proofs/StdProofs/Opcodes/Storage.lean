import StdProofs.Opcodes.Pure

/-! The storage wrappers of `std.opcodes`: `sload` reads the running account's storage and `sstore`
writes it, and `tload` and `tstore` do so for transient storage, by `solcore_opcode`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.sload.definition as OpSload
solcore_prepare Sol.Std.opcodes.sstore.definition as OpSstore
solcore_prepare Sol.Std.opcodes.tload.definition as OpTload
solcore_prepare Sol.Std.opcodes.tstore.definition as OpTstore

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sload (k : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSload.instantiation [] [.word k]) h
      (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_opcode OpSload fuel 0 [Evm.sload]

@[solcore_law] theorem sstore (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSstore.instantiation [] [.word k, .word v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_opcode OpSstore fuel 0

end OpcodeLaw

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem tload_op (k : Word) (h : Heap) :
    CallOutcome (applyFunction p OpTload.instantiation [] [.word k]) h
      (.ok (.word (h.evm.transient k))) h.evm := by
  solcore_opcode OpTload fuel 0 [Evm.tload]

@[solcore_law] theorem tstore_op (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpTstore.instantiation [] [.word k, .word v]) h
      (.ok .unit) (Evm.tstore k v h.evm) := by
  solcore_opcode OpTstore fuel 0
end

end Solcore.Prove.StdLaws
