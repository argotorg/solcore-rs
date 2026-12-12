import StdProofs.Opcodes.Pure

/-! The storage wrappers of `std.opcodes`: `sload` reads the running account's storage and `sstore`
writes it, and `tload` and `tstore` do so for transient storage, by `solcore_opcode`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.sload.definition as Sload
solcore_prepare Sol.Std.opcodes.sstore.definition as Sstore
solcore_prepare Sol.Std.opcodes.tload.definition as Tload
solcore_prepare Sol.Std.opcodes.tstore.definition as Tstore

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

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem tload_op (k : Word) (h : Heap) :
    CallOutcome (applyFunction p Tload.instantiation [] [.word k]) h
      (.ok (.word (h.evm.transient k))) h.evm := by
  solcore_opcode Tload fuel 0 [Evm.tload]

@[solcore_law] theorem tstore_op (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Tstore.instantiation [] [.word k, .word v]) h
      (.ok .unit) (Evm.tstore k v h.evm) := by
  solcore_opcode Tstore fuel 0
end

end Solcore.Prove.StdLaws
