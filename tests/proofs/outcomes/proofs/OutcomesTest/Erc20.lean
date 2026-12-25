import StdProofs
import Sol.Main

/-! `tests/proofs/outcomes` uses the ERC20 example's contract in `src/minierc20.sol`.
`solcore_outcomes` derives the outcomes of `transferFrom` from laws for `caller`, `myrevert`
and `myrequire`. The example's `Main/Transfer.lean` states the results by hand. The examples
below use `solcore_apart` to prove its three slot facts from the contract's `Apart` premise. -/

namespace MiniERC20
open Solcore Solcore.Prove
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)

solcore_prepare Sol.Main.minierc20.caller.definition as Caller
solcore_prepare Sol.Main.minierc20.myrevert.definition as Myrevert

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

solcore_prepare Sol.Main.minierc20.myrequire.definition as Require

section
variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

@[solcore_law] theorem require_true (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool true, .word msg]) h (.ok .unit) h.evm := by
  solcore_run Require

@[solcore_law] theorem require_false (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Require

end

end MiniERC20

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws
open Core (Word)

solcore_field Sol.Main.minierc20.MiniERC20.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.minierc20.MiniERC20.contract["allowance"] as Allowance, allowancesSlot

solcore_apart Sol.Main.minierc20.MiniERC20.contract as Apart

solcore_prepare Sol.Main.minierc20.MiniERC20.contract["transferFrom"] as Transfer
solcore_outcomes Transfer

/-! The example's slots, as `Main/State.lean` has them. -/

def allowanceSlot (owner spender : Word) : Word := mapSlot (mapSlot allowancesSlot owner) spender
def balanceSlot (account : Word) := mapSlot balancesSlot account

/-- `transferFrom_holder`'s and `transferFrom_allowed`'s `slots`: two accounts' balances, when the
accounts differ. -/
example (src dst : Word) (differ : src ≠ dst)
    (apart : Apart [(balancesSlot, src), (balancesSlot, dst)]) :
    balanceSlot src ≠ balanceSlot dst := by
  unfold balanceSlot
  solcore_apart

/-- `transferFrom_allowed`'s `sourceKey`: an allowance and a balance. -/
example (src caller : Word)
    (apart : Apart [(allowancesSlot, src), (mapSlot allowancesSlot src, caller), (balancesSlot, src)]) :
    allowanceSlot src caller ≠ balanceSlot src := by
  unfold allowanceSlot balanceSlot
  solcore_apart

/-- `transferFrom_allowed`'s `destKey`. -/
example (src dst caller : Word)
    (apart : Apart [(allowancesSlot, src), (mapSlot allowancesSlot src, caller), (balancesSlot, dst)]) :
    allowanceSlot src caller ≠ balanceSlot dst := by
  unfold allowanceSlot balanceSlot
  solcore_apart

end MiniERC20
