import Main.MethodFrames
import StdProofs.ABI.Compose

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.MiniERC20.contract["run"] as Run

local notation "thousand" => Word.ofNatModulo 1000
local notation "transferAmount" => Word.ofNatModulo 42

def initialized (s : Evm.State) :=
  Evm.sstore decimalsSlot (Word.ofNatModulo 18) (Evm.sstore ownerSlot (Word.ofNatModulo 0x0123456789abcdef) s)

def runMinted (s : Evm.State) := afterMint (initialized s) thousand
def runFunded (s : Evm.State) :=
  afterApprove (runMinted s) (owner (runMinted s)) (Evm.caller s) thousand
def runMoved (s : Evm.State) :=
  afterAllowed (runFunded s) (owner (runFunded s)) (Evm.caller s) (Evm.caller s) transferAmount

/-- The last expression reads the nested allowance, leaving the inner key in scratch. -/
def afterRun (s : Evm.State) :=
  hashMemory (mapSlot allowancesSlot (owner (runMoved s))) (Evm.caller s) (runMoved s)

def runResult (s : Evm.State) := allowanceOf (runMoved s) (owner (runMoved s)) (Evm.caller s)

/-- The same slot and arithmetic premises as mint and the finite-allowance transfer, at their respective states,
and a clean owner address at each of run's own owner reads. -/
structure RunConditions (s : Evm.State) : Prop where
  mintSlots : balanceSlot (owner (initialized s)) ≠ supplySlot
  mintBalance : AddFits (balanceOf (initialized s) (owner (initialized s))) thousand
  mintSupply : AddFits (totalSupply (initialized s)) thousand
  other : owner (runFunded s) ≠ Evm.caller s
  slots : balanceSlot (owner (runFunded s)) ≠ balanceSlot (Evm.caller s)
  sourceKey : allowanceSlot (owner (runFunded s)) (Evm.caller s) ≠ balanceSlot (owner (runFunded s))
  destKey : allowanceSlot (owner (runFunded s)) (Evm.caller s) ≠ balanceSlot (Evm.caller s)
  finite : allowanceOf (runFunded s) (owner (runFunded s)) (Evm.caller s) ≠ Word.maximum
  allowed : SubFits (allowanceOf (runFunded s) (owner (runFunded s)) (Evm.caller s)) transferAmount
  balance : SubFits (balanceOf (runFunded s) (owner (runFunded s))) transferAmount
  room : AddFits (balanceOf (runFunded s) (Evm.caller s)) transferAmount
  mintedClean : AddressClean (owner (runMinted s))
  fundedClean : AddressClean (owner (runFunded s))
  movedClean : AddressClean (owner (runMoved s))

private theorem owner_approve (s : Evm.State) (src spender amount : Word)
    (sep : ownerSlot ≠ allowanceSlot src spender) : owner (afterApprove s src spender amount) = owner s := by
  simp [afterApprove, owner, storage_other, sep, storage_hashMemory]

private theorem owner_allowed (s : Evm.State) (src dst spender amount : Word)
    (ka : ownerSlot ≠ allowanceSlot src spender) (ks : ownerSlot ≠ balanceSlot src) (kd : ownerSlot ≠ balanceSlot dst) :
    owner (afterAllowed s src dst spender amount) = owner s := by
  simp [afterAllowed, owner, storage_other, kd, ks, ka, storage_hashMemory]

private theorem allowance_approve (s : Evm.State) (src spender amount : Word) :
    allowanceOf (afterApprove s src spender amount) src spender = amount := by
  simp only [allowanceOf, afterApprove, storage_same]

/-- When the allowance and balance writes miss the owner word, run rereads the same allowance it set. -/
theorem runResult_958 (s : Evm.State) (conditions : RunConditions s)
    (key : ownerSlot ≠ allowanceSlot (owner (runMinted s)) (Evm.caller s))
    (src : ownerSlot ≠ balanceSlot (owner (runFunded s))) (dst : ownerSlot ≠ balanceSlot (Evm.caller s)) :
    runResult s = Word.ofNatModulo 958 := by
  have fundedOwner : owner (runFunded s) = owner (runMinted s) :=
    owner_approve (runMinted s) _ _ thousand key
  have sameKey : ownerSlot ≠ allowanceSlot (owner (runFunded s)) (Evm.caller s) := by rw [fundedOwner]; exact key
  have movedOwner : owner (runMoved s) = owner (runFunded s) :=
    owner_allowed (runFunded s) _ _ _ transferAmount sameKey src dst
  have allowance : allowanceOf (runFunded s) (owner (runFunded s)) (Evm.caller s) = thousand := by
    rw [fundedOwner]
    exact allowance_approve (runMinted s) _ _ thousand
  calc
    runResult s = allowanceOf (runMoved s) (owner (runFunded s)) (Evm.caller s) := congrArg
      (fun a => allowanceOf (runMoved s) a (Evm.caller s)) movedOwner
    _ = (allowanceOf (runFunded s) (owner (runFunded s)) (Evm.caller s)).sub transferAmount :=
      allowance_allowed (runFunded s) _ _ _ transferAmount conditions.sourceKey conditions.destKey
    _ = (thousand).sub transferAmount := congrArg (fun x => x.sub transferAmount) allowance
    _ = _ := rfl

variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

private theorem init_framed (h : Heap) :
    CallOutcome (applyFunction p Init.instantiation [] []) h (.ok .unit) (initialized h.evm) := by
  have clean : AddressClean (Word.ofNatModulo 0x0123456789abcdef) := by decide
  solcore_run Init [initialized, address_constructed, uint_constructed, guardedResult, guardedState, AddressClean, clean]

-- Keep each intermediate EVM state abstract while stepping the caller.
private theorem run_calls (s start minted funded moved : Evm.State)
    (init : ∀ cs, CallOutcome (applyFunction p Init.instantiation [] []) ⟨cs,s⟩ (.ok .unit) start)
    (mint : ∀ cs, CallOutcome (applyFunction p Mint.instantiation [] [uintValue thousand]) ⟨cs,start⟩ (.ok .unit) minted)
    (fund : Evm.sstore (allowanceSlot (owner minted) (Evm.caller s)) thousand
      (hashMemory (mapSlot allowancesSlot (owner minted)) (Evm.caller s) minted) = funded)
    (move : ∀ cs, CallOutcome (applyFunction p Transfer.instantiation []
      [addressValue (owner funded),addressValue (Evm.caller s),uintValue transferAmount]) ⟨cs,funded⟩ (.ok (.bool true)) moved)
    (mintedClean : AddressClean (owner minted)) (fundedClean : AddressClean (owner funded))
    (movedClean : AddressClean (owner moved)) :
    Framed (applyFunction p Run.instantiation [] []) s (.ok (uintValue (allowanceOf moved (owner moved) (Evm.caller s))))
      (hashMemory (mapSlot allowancesSlot (owner moved)) (Evm.caller s) moved) := by
  intro cs
  simp only [owner, allowanceSlot] at fund move mintedClean fundedClean movedClean
  solcore_run Run [uint_constructed, fund, allowanceOf, allowanceSlot, owner, guardedResult, guardedState, AddressClean,
    mintedClean, fundedClean, movedClean]

theorem run_framed (s : Evm.State) (conditions : RunConditions s) :
    Framed (applyFunction p Run.instantiation [] []) s (.ok (uintValue (runResult s))) (afterRun s) := by
  -- Mint's own owner read is at `initialized s`, which holds the clean constant owner.
  have initClean : AddressClean (owner (initialized s)) := by
    rw [owner, initialized, storage_other _ _ _ _ (by decide), storage_same]
    decide
  apply run_calls ext s (initialized s) (runMinted s) (runFunded s) (runMoved s)
  · exact fun cs => init_framed ext ⟨cs,s⟩
  · exact fun cs => mint_framed ext ⟨cs,initialized s⟩ thousand initClean conditions.mintSlots conditions.mintBalance
      conditions.mintSupply
  · unfold runFunded afterApprove
    rw [hashMemory_last]
  · exact fun cs => allowed_framed ext _ _ _ ⟨cs,runFunded s⟩ conditions.other conditions.slots conditions.sourceKey
      conditions.destKey conditions.finite conditions.allowed conditions.balance conditions.room
  · exact conditions.mintedClean
  · exact conditions.fundedClean
  · exact conditions.movedClean

theorem run_returns (s : Evm.State) (conditions : RunConditions s) :
    Returns p (Run.body p) [] [] s (uintValue (runResult s)) (afterRun s) := by
  apply returns_of_outcome
  rintro ⟨cs,_⟩ rfl
  rw [← applyFunction_of_instance (Run.instance_eq p ext)]
  exact ⟨_,run_framed ext _ conditions cs,rfl⟩

end MiniERC20

