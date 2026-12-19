import Main.State
import Main.Calls

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

/-- The source literal for "token/insufficient-balance" as one big-endian word. -/
def insufficientBalance := Word.ofNatModulo 0x746f6b656e2f696e73756666696369656e742d62616c616e6365

solcore_prepare Sol.Main.main.MiniERC20.contract["transferFrom"] as Transfer

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

/-- The prototype postcondition is `r = true ∧ balanceOf final caller = (balanceOf s caller).sub amount
∧ balanceOf final dst = (balanceOf s dst).add amount`. -/
theorem transferFrom_holder (caller dst amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (slots : balanceSlot caller ≠ balanceSlot dst) (bal : SubFits (balanceOf s caller) amount)
    (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue caller, addressValue dst, uintValue amount] s
      (.bool true) (afterTransfer s caller dst amount) := by
  subst caller
  apply returns_of_outcome
  intro h start
  subst s
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot] at distinct bal room
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, StdLaws.checkedResult, checkedState, bal, room]

/-- The prototype postcondition is `r = true ∧ balanceOf final src = (balanceOf s src).sub amount
∧ balanceOf final dst = (balanceOf s dst).add amount
∧ allowanceOf final src caller = (allowanceOf s src caller).sub amount`. -/
theorem transferFrom_allowed (src dst caller amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (other : src ≠ caller) (slots : balanceSlot src ≠ balanceSlot dst)
    (sourceKey : allowanceSlot src caller ≠ balanceSlot src) (destKey : allowanceSlot src caller ≠ balanceSlot dst)
    (finite : allowanceOf s src caller ≠ Word.maximum) (allowed : SubFits (allowanceOf s src caller) amount)
    (bal : SubFits (balanceOf s src) amount) (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (.bool true) (afterAllowed s src dst caller amount) := by
  subst caller
  apply returns_of_outcome
  intro h start
  subst s
  have sd := Ne.symm slots
  have sa := Ne.symm sourceKey
  have da := Ne.symm destKey
  simp only [balanceOf, balanceSlot, allowanceOf, allowanceSlot] at sd sa da bal room finite allowed
  solcore_run Transfer [afterAllowed, balanceOf, balanceSlot, allowanceOf, allowanceSlot,
    StdLaws.checkedResult, checkedState, other, finite, allowed, bal, room]

/-- The prototype postcondition admits only a fault with `data = wordBytes insufficientBalance`.
The first require checks the source balance before any allowance or destination lookup. -/
theorem transferFrom_insufficient (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    Reverts p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (Evm.wordBytes insufficientBalance) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  simp only [balanceOf, balanceSlot] at lacks
  solcore_run Transfer [insufficientBalance, lacks]

end MiniERC20
