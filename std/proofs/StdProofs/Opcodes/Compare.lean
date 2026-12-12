import StdProofs.Comparison

/-! `std.opcodes.lt` and `std.opcodes.xor`, after `Comparison`: `lt`'s law gives `Comparison`'s
`flagWord`, and `WordHelpers` declares a private law named `xor_op`, which a public one in scope
would clash with. The other word wrappers are in `Opcodes/Pure`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.lt.definition as OpLt
solcore_prepare Sol.Std.opcodes.xor.definition as OpXor

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem lt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpLt.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a < b))))) h.evm := by
  solcore_opcode OpLt fuel 0 [Evm.lt]

@[solcore_law] theorem xor_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpXor.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitXor b))) h.evm := by
  solcore_opcode OpXor fuel 0 [Evm.xor]
end

end Solcore.Prove.StdLaws
