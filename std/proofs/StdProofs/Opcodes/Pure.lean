import SolStd.Std
import Solcore.Prove.Tactic.Opcode

/-! The word wrappers of `std.opcodes`: each gives a `Word` function of its arguments and leaves the
state, by `solcore_opcode`. `lt` and `xor` are in `Opcodes/Compare`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.add.definition as Add
solcore_prepare Sol.Std.opcodes.and.definition as AndOp
solcore_prepare Sol.Std.opcodes.div.definition as Div
solcore_prepare Sol.Std.opcodes.eq.definition as Eq
solcore_prepare Sol.Std.opcodes.gt.definition as Gt
solcore_prepare Sol.Std.opcodes.iszero.definition as IsZero
solcore_prepare Sol.Std.opcodes.mod.definition as Mod
solcore_prepare Sol.Std.opcodes.mul.definition as Mul
solcore_prepare Sol.Std.opcodes.not.definition as Not
solcore_prepare Sol.Std.opcodes.or.definition as Or
solcore_prepare Sol.Std.opcodes.shl.definition as Shl
solcore_prepare Sol.Std.opcodes.shr.definition as Shr
solcore_prepare Sol.Std.opcodes.signextend.definition as SignExtendOp
solcore_prepare Sol.Std.opcodes.sub.definition as Sub
solcore_prepare Sol.Std.opcodes.addmod.definition as OpAddmod
solcore_prepare Sol.Std.opcodes.mulmod.definition as OpMulmod
solcore_prepare Sol.Std.opcodes.exp.definition as OpExp
solcore_prepare Sol.Std.opcodes.byte.definition as OpByte
solcore_prepare Sol.Std.opcodes.clz.definition as OpClz

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem add (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p Add.instantiation [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_opcode Add fuel 0 [Evm.add]

theorem eq (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Eq.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.eq a b h.evm))) h.evm := by
  solcore_opcode Eq fuel 0

theorem gt (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Gt.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.gt a b h.evm))) h.evm := by
  solcore_opcode Gt fuel 0

theorem bitOr (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Or.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.or a b h.evm))) h.evm := by
  solcore_opcode Or fuel 0

theorem shl (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Shl.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.shl a b h.evm))) h.evm := by
  solcore_opcode Shl fuel 0

theorem sub (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Sub.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.sub a b h.evm))) h.evm := by
  solcore_opcode Sub fuel 0

theorem bitNot (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Not.instantiation [] [.word v]) h
      (.ok (.word (Evm.not v h.evm))) h.evm := by
  solcore_opcode Not fuel 0

end OpcodeLaw

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p AndOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitAnd b))) h.evm := by
  solcore_opcode AndOp fuel 0

@[solcore_law] theorem signextend_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SignExtendOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.signExtend b))) h.evm := by
  solcore_opcode SignExtendOp fuel 0

@[solcore_law] theorem shr_law (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p Shr.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftRight n))) h.evm := by
  solcore_opcode Shr fuel 0 [Evm.shr]

@[solcore_law] theorem mul_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Mul.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.mul b))) h.evm := by
  solcore_opcode Mul fuel 0 [Evm.mul]

@[solcore_law] theorem div_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Div.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.udiv b))) h.evm := by
  solcore_opcode Div fuel 0 [Evm.div]

@[solcore_law] theorem mod_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Mod.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.umod b))) h.evm := by
  solcore_opcode Mod fuel 0 [Evm.mod]

@[solcore_law] theorem iszero_op (v : Word) (h : Heap) :
    CallOutcome (applyFunction p IsZero.instantiation [] [.word v]) h
      (.ok (.word (Evm.iszero v h.evm))) h.evm := by
  solcore_opcode IsZero fuel 0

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
end

end Solcore.Prove.StdLaws
