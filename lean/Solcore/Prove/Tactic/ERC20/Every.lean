import Solcore.Prove.Tactic.Every
import Solcore.Prove.Determinism.Test.LoadedCatalog
import Solcore.Prove.Tactic.ERC20.Approve
import Solcore.Prove.Tactic.ERC20.Transfer

/-! The five external-entry theorems at the loaded MiniERC20 program. -/
namespace Solcore.Prove.Tactic.ERC20
open StdLaws SourceSemantics Dynamic Eval Determinism
open Core (Word)
local instance : FormAdmission := .withFaults

private abbrev catalog := Determinism.Test.mainFaultCatalog
local notation "main" => Sol.Main.program

private theorem approveFrame : FrameAdmitted main (Approve.body main).context (Approve.body main).source :=
  function_frame catalog.bodies (functionInstance?_sound (Approve.instance_eq _ (.refl _)))

private theorem mintFrame : FrameAdmitted main (Mint.body main).context (Mint.body main).source :=
  function_frame catalog.bodies (functionInstance?_sound (Mint.instance_eq _ (.refl _)))

private theorem transferFrame : FrameAdmitted main (Transfer.body main).context (Transfer.body main).source :=
  function_frame catalog.bodies (functionInstance?_sound (Transfer.instance_eq _ (.refl _)))

variable (laws : ExclusionLaws main)
include laws

theorem approve_every (caller spender amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller) :
    EntryReturns main (Approve.body main) [] [addressValue spender, uintValue amount] s (.bool true)
      (Evm.sstore (allowanceSlot caller spender) amount
        (hashMemory (mapSlot (Word.ofNatModulo 5) caller) spender (hashMemory (Word.ofNatModulo 5) caller s))) :=
  Returns.atEntry catalog laws approveFrame rfl
    (approve_returns (.refl _) caller spender amount s calledBy)

theorem mint_every (amount : Word) (s : Evm.State) (slots : balanceSlot (owner s) ≠ supplySlot)
    (bal : AddFits (balanceOf s (owner s)) amount) (supply : AddFits (totalSupply s) amount) :
    EntryReturns main (Mint.body main) [] [uintValue amount] s .unit (afterMint s amount) :=
  Returns.atEntry catalog laws mintFrame rfl
    (mint_returns (.refl _) amount s slots bal supply)

theorem transferFrom_holder_every (caller dst amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (slots : balanceSlot caller ≠ balanceSlot dst) (bal : SubFits (balanceOf s caller) amount)
    (room : AddFits (balanceOf s dst) amount) :
    EntryReturns main (Transfer.body main) [] [addressValue caller, addressValue dst, uintValue amount] s
      (.bool true) (afterTransfer s caller dst amount) :=
  Returns.atEntry catalog laws transferFrame rfl
    (transferFrom_holder (.refl _) caller dst amount s calledBy slots bal room)

theorem transferFrom_allowed_every (src dst caller amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (other : src ≠ caller) (slots : balanceSlot src ≠ balanceSlot dst)
    (sourceKey : allowanceSlot src caller ≠ balanceSlot src) (destKey : allowanceSlot src caller ≠ balanceSlot dst)
    (finite : allowanceOf s src caller ≠ Word.maximum) (allowed : SubFits (allowanceOf s src caller) amount)
    (bal : SubFits (balanceOf s src) amount) (room : AddFits (balanceOf s dst) amount) :
    EntryReturns main (Transfer.body main) [] [addressValue src, addressValue dst, uintValue amount] s
      (.bool true) (afterAllowed s src dst caller amount) :=
  Returns.atEntry catalog laws transferFrame rfl
    (transferFrom_allowed (.refl _) src dst caller amount s calledBy other slots sourceKey destKey finite allowed bal room)

theorem transferFrom_insufficient_every (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    EntryReverts main (Transfer.body main) [] [addressValue src, addressValue dst, uintValue amount] s
      (Evm.wordBytes insufficientBalance) :=
  Reverts.atEntry catalog laws transferFrame rfl
    (transferFrom_insufficient (.refl _) src dst amount s low)

end Solcore.Prove.Tactic.ERC20
