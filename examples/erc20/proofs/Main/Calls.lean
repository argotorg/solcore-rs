import Sol.Main
import StdProofs

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)

solcore_prepare Sol.Main.main.caller.definition as Caller
solcore_prepare Sol.Main.main.myrevert.definition as Myrevert

/-- The contract writes the message at offset zero before reverting with those 32 bytes. -/
def messageState (msg : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 msg, memorySize := max s.memorySize 32 }

@[solcore_law] theorem caller_law {p} (ext : Sol.Main.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p Caller.instantiation [] []) h
      (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  have clean := caller_clean h.evm
  solcore_opcode Caller fuel 0 [nominalWord, guardedResult, guardedState, AddressClean, clean]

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

@[solcore_law] theorem myrevert_law {p} (ext : Sol.Main.program.Extends p) (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Myrevert.instantiation [] [.word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_opcode Myrevert fuel 0 [storeMessage, revertMessage]

solcore_prepare Sol.Main.main.myrequire.definition as Require

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

@[solcore_law] theorem require_true (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool true, .word msg]) h (.ok .unit) h.evm := by
  solcore_run Require

@[solcore_law] theorem require_false (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Require

theorem myrequire_reverts (msg : Word) (s : Evm.State) :
    Reverts p (Require.body p) [] [.bool false, .word msg] s (Evm.wordBytes msg) := by
  solcore_project Require

end MiniERC20
