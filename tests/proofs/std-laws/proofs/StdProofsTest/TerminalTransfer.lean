import StdProofsTest.Main
import Solcore.Prove.Tactic.Every

/-! A terminal revert from `transferFrom`'s `require`, exact at the method's entry (moved from
solcore-lean's `Tactic/Test/TerminalTransfer.lean`). -/

namespace Solcore.Prove.StdProofsTest.TerminalTransfer
open StdLaws SourceSemantics Dynamic Eval Determinism
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)
local instance terminalTransferAdmission : FormAdmission := .withFaults

solcore_prepare Sol.Main.minierc20.caller.definition as Caller
solcore_prepare Sol.Main.minierc20.myrevert.definition as Myrevert

/-- The contract writes the message at offset zero before reverting with those 32 bytes. -/
def messageState (msg : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 msg, memorySize := max s.memorySize 32 }

/-- The contract's `caller()` returns `address(res)`, which checks its word; the model's caller
is always clean (`caller_clean`). -/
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

solcore_prepare Sol.Main.minierc20.myrequire.definition as Require

section
variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

@[solcore_law] theorem require_false (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Require


end

solcore_field Sol.Main.minierc20.MiniERC20.contract["balances"] as Balances, balancesSlot

def balanceOf (s : Evm.State) (account : Word) := s.storage (mapSlot balancesSlot account)

/-- The source literal for "token/insufficient-balance" as one big-endian word. -/
def insufficientBalance := Word.ofNatModulo 0x746f6b656e2f696e73756666696369656e742d62616c616e6365

solcore_prepare Sol.Main.minierc20.MiniERC20.contract["transferFrom"] as Transfer

private theorem insufficient {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
    (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    Reverts p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (Evm.wordBytes insufficientBalance) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  simp only [balanceOf] at lacks
  solcore_run Transfer [insufficientBalance, lacks]

theorem transferFrom_insufficient_exact (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    EntryRevertsExact Sol.Main.program (Transfer.body Sol.Main.program) []
      [addressValue src, addressValue dst, uintValue amount] s (Evm.wordBytes insufficientBalance) :=
  Reverts.atEntryExact Sol.Main.faultCatalog
    (function_frame Sol.Main.faultCatalog.bodies (functionInstance?_sound (Transfer.instance_eq _ (.refl _))))
    rfl (insufficient (.refl _) src dst amount s low)

end Solcore.Prove.StdProofsTest.TerminalTransfer
