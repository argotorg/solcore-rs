import Solcore.Prove.Tactic.ERC20.Model

/-! The outstanding assembly laws of the three ERC20 methods. -/
namespace Solcore.Prove.Tactic.ERC20
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.myrevert.signature as Myrevert
solcore_prepare Sol.Std.opcodes.eq.signature as Eq
solcore_prepare Sol.Std.opcodes.gt.signature as Gt
solcore_prepare Sol.Std.opcodes.not.signature as Not
solcore_prepare Sol.Std.opcodes.or.signature as Or
solcore_prepare Sol.Std.opcodes.revert_.signature as RevertOp
solcore_prepare Sol.Std.opcodes.shl.signature as Shl
solcore_prepare Sol.Std.opcodes.sload.signature as Sload
solcore_prepare Sol.Std.opcodes.sub.signature as Sub

/-- The source fault carries the bytes observed by a caller. Its heap is private. -/
def RevertOutcome (action : EvalM Value) (h : Heap) (bytes : Evm.Bytes) : Prop :=
  ∃ reason state, revertData? reason = some bytes ∧ CallOutcome action h (.error (.fault reason)) state

abbrev WordBinaryLaw (p : SourceSemantics.Program) (inst : DeclarationInstantiation)
    (op : Word → Word → Evm.State → Word) := ∀ (a b : Word) (h : Heap),
  CallOutcome (applyFunction p inst [] [.word a, .word b]) h (.ok (.word (op a b h.evm))) h.evm

/-- One record for the whole path. The approve theorem uses its five-field projection. -/
structure AssemblyLaws (p : SourceSemantics.Program) : Prop extends ApproveAssembly p where
  eq : WordBinaryLaw p Eq.instantiation Evm.eq
  gt : WordBinaryLaw p Gt.instantiation Evm.gt
  bitOr : WordBinaryLaw p Or.instantiation Evm.or
  shl : WordBinaryLaw p Shl.instantiation Evm.shl
  sub : WordBinaryLaw p Sub.instantiation Evm.sub
  bitNot : ∀ (v : Word) (h : Heap), CallOutcome (applyFunction p Not.instantiation [] [.word v]) h
    (.ok (.word (Evm.not v h.evm))) h.evm
  sload : ∀ (k : Word) (h : Heap), CallOutcome (applyFunction p Sload.instantiation [] [.word k]) h
    (.ok (.word (h.evm.storage k))) h.evm
  revertOp : ∀ (o n : Word) (h : Heap) bytes final,
    Evm.revert o n h.evm = .halt (.revert bytes) final →
    RevertOutcome (applyFunction p RevertOp.instantiation [] [.word o, .word n]) h bytes
  myrevert : ∀ (msg : Word) (h : Heap),
    RevertOutcome (applyFunction p Myrevert.instantiation [] [.word msg]) h (Evm.wordBytes msg)

end Solcore.Prove.Tactic.ERC20
