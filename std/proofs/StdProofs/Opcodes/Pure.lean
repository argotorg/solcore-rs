import SolStd.Std
import Solcore.Prove.Tactic.Opcode

/-! The word wrappers of `std.opcodes`: each gives a `Word` function of its arguments and leaves the
state, by `solcore_opcode`. A comparison (`eq_op`, `gt_op`, `lt_op`) gives `flagWord` of its
result, which `toBool_flag`, `flag_eq_zero`, `or_flags` and `and_flags` read back. `slt` and `sgt`
are prepared here; their laws (`slt_op`, `sgt_op`) are `SignedBasics`', stated with its
`signedInt`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.add.definition as OpAdd
solcore_prepare Sol.Std.opcodes.and.definition as OpAnd
solcore_prepare Sol.Std.opcodes.div.definition as OpDiv
solcore_prepare Sol.Std.opcodes.eq.definition as OpEq
solcore_prepare Sol.Std.opcodes.gt.definition as OpGt
solcore_prepare Sol.Std.opcodes.iszero.definition as OpIszero
solcore_prepare Sol.Std.opcodes.mod.definition as OpMod
solcore_prepare Sol.Std.opcodes.mul.definition as OpMul
solcore_prepare Sol.Std.opcodes.not.definition as OpNot
solcore_prepare Sol.Std.opcodes.or.definition as OpOr
solcore_prepare Sol.Std.opcodes.shl.definition as OpShl
solcore_prepare Sol.Std.opcodes.shr.definition as OpShr
solcore_prepare Sol.Std.opcodes.signextend.definition as OpSignextend
solcore_prepare Sol.Std.opcodes.sub.definition as OpSub
solcore_prepare Sol.Std.opcodes.addmod.definition as OpAddmod
solcore_prepare Sol.Std.opcodes.mulmod.definition as OpMulmod
solcore_prepare Sol.Std.opcodes.exp.definition as OpExp
solcore_prepare Sol.Std.opcodes.byte.definition as OpByte
solcore_prepare Sol.Std.opcodes.clz.definition as OpClz
solcore_prepare Sol.Std.opcodes.lt.definition as OpLt
solcore_prepare Sol.Std.opcodes.xor.definition as OpXor
solcore_prepare Sol.Std.opcodes.sdiv.definition as OpSdiv
solcore_prepare Sol.Std.opcodes.smod.definition as OpSmod
solcore_prepare Sol.Std.opcodes.sar.definition as OpSar
solcore_prepare Sol.Std.opcodes.slt.definition as OpSlt
solcore_prepare Sol.Std.opcodes.sgt.definition as OpSgt

/-- The word an EVM comparison gives: 1 for true, 0 for false. -/
def flagWord (b : Bool) : Word := if b then Word.ofNatModulo 1 else Word.zero

@[solcore_eval] theorem toBool_flag (b : Bool) : decide (flagWord b ≠ Word.zero) = b := by
  cases b <;> decide

@[solcore_eval] theorem flag_eq_zero (b : Bool) : decide (flagWord b = Word.zero) = !b := by
  cases b <;> decide

@[solcore_eval] theorem or_flags (a b : Bool) :
    (flagWord a).bitOr (flagWord b) = flagWord (a || b) := by cases a <;> cases b <;> rfl

/-- `and` of two flags is the flag of both. -/
@[solcore_eval] theorem and_flags (a b : Bool) :
    (flagWord a).bitAnd (flagWord b) = flagWord (a && b) := by cases a <;> cases b <;> rfl

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem add (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p OpAdd.instantiation [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_opcode OpAdd fuel 0 [Evm.add]

theorem eq (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpEq.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.eq a b h.evm))) h.evm := by
  solcore_opcode OpEq fuel 0

theorem gt (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpGt.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.gt a b h.evm))) h.evm := by
  solcore_opcode OpGt fuel 0

theorem bitOr (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpOr.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.or a b h.evm))) h.evm := by
  solcore_opcode OpOr fuel 0

theorem shl (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpShl.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.shl a b h.evm))) h.evm := by
  solcore_opcode OpShl fuel 0

theorem sub (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSub.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.sub a b h.evm))) h.evm := by
  solcore_opcode OpSub fuel 0

theorem bitNot (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpNot.instantiation [] [.word v]) h
      (.ok (.word (Evm.not v h.evm))) h.evm := by
  solcore_opcode OpNot fuel 0

end OpcodeLaw

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpAnd.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitAnd b))) h.evm := by
  solcore_opcode OpAnd fuel 0

@[solcore_law] theorem signextend_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSignextend.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.signExtend b))) h.evm := by
  solcore_opcode OpSignextend fuel 0

@[solcore_law] theorem shr_law (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p OpShr.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftRight n))) h.evm := by
  solcore_opcode OpShr fuel 0 [Evm.shr]

@[solcore_law] theorem mul_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMul.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.mul b))) h.evm := by
  solcore_opcode OpMul fuel 0 [Evm.mul]

@[solcore_law] theorem div_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpDiv.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.udiv b))) h.evm := by
  solcore_opcode OpDiv fuel 0 [Evm.div]

@[solcore_law] theorem mod_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMod.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.umod b))) h.evm := by
  solcore_opcode OpMod fuel 0 [Evm.mod]

@[solcore_law] theorem iszero_op (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpIszero.instantiation [] [.word v]) h
      (.ok (.word (Evm.iszero v h.evm))) h.evm := by
  solcore_opcode OpIszero fuel 0

@[solcore_law] theorem addmod_op (a b c : Word) (h : Heap) :
    CallOutcome (applyFunction p OpAddmod.instantiation [] [.word a, .word b, .word c]) h
      (.ok (.word (a.addMod b c))) h.evm := by
  solcore_opcode OpAddmod fuel 0 [Evm.addmod]

@[solcore_law] theorem mulmod_op (a b c : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMulmod.instantiation [] [.word a, .word b, .word c]) h
      (.ok (.word (a.mulMod b c))) h.evm := by
  solcore_opcode OpMulmod fuel 0 [Evm.mulmod]

@[solcore_law] theorem exp_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.pow b))) h.evm := by
  solcore_opcode OpExp fuel 0 [Evm.exp]

@[solcore_law] theorem byte_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpByte.instantiation [] [.word a, .word b]) h
      (.ok (.word (Word.byteAt a b))) h.evm := by
  solcore_opcode OpByte fuel 0 [Evm.byte]

@[solcore_law] theorem clz_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpClz.instantiation [] [.word a]) h
      (.ok (.word a.clz)) h.evm := by
  solcore_opcode OpClz fuel 0 [Evm.clz]

@[solcore_law] theorem eq_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpEq.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a = b))))) h.evm := by
  have run := OpcodeLaw.eq ext a b h
  change CallOutcome (applyFunction p OpEq.instantiation [] [.word a, .word b]) h
    (.ok (.word (flagWord (a == b)))) h.evm at run
  simpa only [Bool.beq_eq_decide_eq] using run

@[solcore_law] theorem gt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpGt.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a > b))))) h.evm := OpcodeLaw.gt ext a b h

@[solcore_law] theorem or_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpOr.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitOr b))) h.evm := OpcodeLaw.bitOr ext a b h

@[solcore_law] theorem not_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpNot.instantiation [] [.word a]) h
      (.ok (.word a.bitNot)) h.evm := OpcodeLaw.bitNot ext a h

@[solcore_law] theorem shl_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpShl.instantiation [] [.word a, .word b]) h
      (.ok (.word (b.shiftLeft a))) h.evm := OpcodeLaw.shl ext a b h

@[solcore_law] theorem sub_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSub.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.sub b))) h.evm := OpcodeLaw.sub ext a b h

@[solcore_law] theorem sdiv_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSdiv.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.sdiv b))) h.evm := by
  solcore_opcode OpSdiv fuel 0 [Evm.sdiv]

@[solcore_law] theorem smod_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSmod.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.smod b))) h.evm := by
  solcore_opcode OpSmod fuel 0 [Evm.smod]

@[solcore_law] theorem sar_op (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p OpSar.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftArithmeticRight n))) h.evm := by
  solcore_opcode OpSar fuel 0 [Evm.sar]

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
