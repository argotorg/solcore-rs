import SolStd.Std
import Solcore.Prove.Tactic.Opcode

/-! Call laws of the loaded std assembly wrappers. -/
namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.opcodes.add.definition as Add
solcore_prepare Sol.Std.opcodes.and.definition as AndOp
solcore_prepare Sol.Std.opcodes.eq.definition as Eq
solcore_prepare Sol.Std.opcodes.gt.definition as Gt
solcore_prepare Sol.Std.opcodes.keccak256.definition as Keccak
solcore_prepare Sol.Std.opcodes.mstore.definition as Mstore
solcore_prepare Sol.Std.opcodes.not.definition as Not
solcore_prepare Sol.Std.opcodes.or.definition as Or
solcore_prepare Sol.Std.opcodes.revert_.definition as RevertOp
solcore_prepare Sol.Std.opcodes.shl.definition as Shl
solcore_prepare Sol.Std.opcodes.shr.definition as Shr
solcore_prepare Sol.Std.opcodes.signextend.definition as SignExtendOp
solcore_prepare Sol.Std.opcodes.sload.definition as Sload
solcore_prepare Sol.Std.opcodes.sstore.definition as Sstore
solcore_prepare Sol.Std.opcodes.sub.definition as Sub

abbrev AddLaw (p : SourceSemantics.Program) := ∀ (x y : Word) (h : Heap),
  CallOutcome (applyFunction p Add.instantiation [] [.word x, .word y]) h (.ok (.word (x.add y))) h.evm

abbrev MStoreLaw (p : SourceSemantics.Program) := ∀ (o x : Word) (h : Heap) final,
  Evm.mstore o x h.evm = .next none final →
  CallOutcome (applyFunction p Mstore.instantiation [] [.word o, .word x]) h (.ok .unit) final

abbrev KeccakLaw (p : SourceSemantics.Program) := ∀ (o n : Word) (h : Heap) hash final,
  Evm.keccak256 o n h.evm = .next (some hash) final →
  CallOutcome (applyFunction p Keccak.instantiation [] [.word o, .word n]) h (.ok (.word hash)) final

abbrev SStoreLaw (p : SourceSemantics.Program) := ∀ (k v : Word) (h : Heap),
  CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm)

abbrev RevertLaw (p : SourceSemantics.Program) := ∀ (o n : Word) (h : Heap) bytes final,
  Evm.revert o n h.evm = .halt (.revert bytes) final →
    CallOutcome (applyFunction p RevertOp.instantiation [] [.word o, .word n]) h
      (.error (.fault (.halted (.revert bytes)))) final

abbrev WordBinaryLaw (p : SourceSemantics.Program) (inst : DeclarationInstantiation)
    (op : Word → Word → Evm.State → Word) := ∀ (a b : Word) (h : Heap),
  CallOutcome (applyFunction p inst [] [.word a, .word b]) h (.ok (.word (op a b h.evm))) h.evm

/-- Word operations shared by the loaded comparison and checked arithmetic laws. -/
structure WordOps (p : SourceSemantics.Program) : Prop where
  eq : WordBinaryLaw p Eq.instantiation Evm.eq
  gt : WordBinaryLaw p Gt.instantiation Evm.gt
  bitOr : WordBinaryLaw p Or.instantiation Evm.or
  shl : WordBinaryLaw p Shl.instantiation Evm.shl
  sub : WordBinaryLaw p Sub.instantiation Evm.sub
  bitNot : ∀ (v : Word) (h : Heap), CallOutcome (applyFunction p Not.instantiation [] [.word v]) h
    (.ok (.word (Evm.not v h.evm))) h.evm

abbrev SLoadLaw (p : SourceSemantics.Program) := ∀ (k : Word) (h : Heap),
  CallOutcome (applyFunction p Sload.instantiation [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm

structure StdAssemblyLaws (p : SourceSemantics.Program) : Prop extends WordOps p where
  add : AddLaw p
  mstore : MStoreLaw p
  keccak256 : KeccakLaw p
  sstore : SStoreLaw p
  sload : SLoadLaw p
  revertOp : RevertLaw p

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

theorem add : AddLaw p := by
  intro a b h
  solcore_opcode Add at 0 [Evm.add]

theorem eq : WordBinaryLaw p Eq.instantiation Evm.eq := by
  intro a b h
  solcore_opcode Eq at 0

theorem gt : WordBinaryLaw p Gt.instantiation Evm.gt := by
  intro a b h
  solcore_opcode Gt at 0

theorem bitOr : WordBinaryLaw p Or.instantiation Evm.or := by
  intro a b h
  solcore_opcode Or at 0

theorem shl : WordBinaryLaw p Shl.instantiation Evm.shl := by
  intro a b h
  solcore_opcode Shl at 0

theorem sub : WordBinaryLaw p Sub.instantiation Evm.sub := by
  intro a b h
  solcore_opcode Sub at 0

theorem bitNot (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Not.instantiation [] [.word v]) h (.ok (.word (Evm.not v h.evm))) h.evm := by
  solcore_opcode Not at 0

theorem sload : SLoadLaw p := by
  intro k h
  solcore_opcode Sload at 0 [Evm.sload]

theorem sstore : SStoreLaw p := by
  intro k v h
  solcore_opcode Sstore at 0

theorem mstore : MStoreLaw p := by
  intro o x h final step
  solcore_opcode Mstore at 0 [step]

theorem keccak256 : KeccakLaw p := by
  intro o n h hash final step
  solcore_opcode Keccak at 0 [step]

theorem revertOp : RevertLaw p := by
  intro o n h bytes final step
  solcore_opcode RevertOp at 0 [step]

attribute [solcore_law] add sload sstore

end OpcodeLaw

theorem StdAssemblyLaws.of_extends {p} (ext : Sol.Std.program.Extends p) : StdAssemblyLaws p :=
  ⟨⟨OpcodeLaw.eq ext, OpcodeLaw.gt ext, OpcodeLaw.bitOr ext, OpcodeLaw.shl ext,
    OpcodeLaw.sub ext, OpcodeLaw.bitNot ext⟩, OpcodeLaw.add ext, OpcodeLaw.mstore ext,
    OpcodeLaw.keccak256 ext, OpcodeLaw.sstore ext, OpcodeLaw.sload ext, OpcodeLaw.revertOp ext⟩

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p AndOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitAnd b))) h.evm := by
  solcore_opcode AndOp at 0

@[solcore_law] theorem signextend_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SignExtendOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.signExtend b))) h.evm := by
  solcore_opcode SignExtendOp at 0

@[solcore_law] theorem shr_law (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p Shr.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftRight n))) h.evm := by
  solcore_opcode Shr at 0 [Evm.shr]
end

end Solcore.Prove.StdLaws
