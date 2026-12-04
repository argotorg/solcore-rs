import Solcore.Prove.Tactic.ERC20.Model

/-! The assembly laws of the three ERC20 methods. -/
namespace Solcore.Prove.Tactic.ERC20
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.myrevert.definition as Myrevert

/-- The contract writes the message at offset zero before reverting with those 32 bytes. -/
def messageState (msg : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 msg, memorySize := max s.memorySize 32 }

abbrev MessageRevertLaw (p : SourceSemantics.Program) := ∀ (msg : Word) (h : Heap),
  CallOutcome (applyFunction p Myrevert.instantiation [] [.word msg]) h
    (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm)

/-- The assembly interface shared by the three contract methods. -/
structure AssemblyLaws (p : SourceSemantics.Program) : Prop extends ApproveAssembly p, WordOps p where
  sload : SLoadLaw p
  revertOp : RevertLaw p
  myrevert : MessageRevertLaw p

namespace OpcodeLaw

theorem caller {p} (ext : Sol.Main.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p Caller.instantiation [] []) h
      (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  solcore_opcode Caller at 0 [wrapped]

private theorem storeMessage (msg : Word) (s : Evm.State) :
    Evm.mstore Word.zero msg s = .next none (messageState msg s) := rfl

private theorem revertMessage (msg : Word) (s : Evm.State) :
    Evm.revert Word.zero (Word.ofNatModulo 32) (messageState msg s) =
      .halt (.revert (Evm.wordBytes msg)) (messageState msg s) := by
  have read : Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32 = Evm.wordBytes msg := by
    unfold Evm.writeWord
    rw [← Evm.wordBytes_length msg, Evm.readBytes_writeBytes]
  change Evm.Result.halt (.revert (Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32))
      { messageState msg s with memorySize := max (max s.memorySize 32) 32 } = _
  rw [read, Nat.max_assoc, Nat.max_self]
  rfl

theorem myrevert {p} (ext : Sol.Main.program.Extends p) : MessageRevertLaw p := by
  intro msg h
  solcore_opcode Myrevert at 0 [storeMessage, revertMessage]

end OpcodeLaw

/-- All fourteen hypotheses follow from the loaded prefix, for every extension. -/
theorem AssemblyLaws.of_extends {p} (ext : Sol.Main.program.Extends p) : AssemblyLaws p :=
  let ops := StdAssemblyLaws.of_extends (Sol.Main.extends.trans ext)
  ⟨⟨OpcodeLaw.caller ext, ops.add, ops.mstore, ops.keccak256, ops.sstore⟩,
    ops.toWordOps, ops.sload, ops.revertOp, OpcodeLaw.myrevert ext⟩

end Solcore.Prove.Tactic.ERC20
