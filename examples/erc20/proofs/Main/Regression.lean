import Main.Every

open Solcore Solcore.Prove

namespace MiniERC20
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

-- A further method on the same contract, using its existing owner field.
solcore_field Sol.Main.main.MiniERC20.contract["decimals"] as Decimals, decimalsSlot
solcore_prepare Sol.Main.main.MiniERC20.contract["init"] as Init

theorem init_returns {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State) :
    Returns p (Init.body p) [] [] s .unit (Evm.sstore decimalsSlot (Word.ofNatModulo 18)
      (Evm.sstore ownerSlot (Word.ofNatModulo 0x0123456789abcdef) s)) := by
  have clean : AddressClean (Word.ofNatModulo 0x0123456789abcdef) := by decide
  solcore_run Init [StdLaws.address_constructed, StdLaws.uint_constructed, guardedResult, guardedState, AddressClean, clean]

example : Sol.Main.main.MiniERC20.contract.sourceFunction? "approve" = some Approve.instantiation.declaration :=
  Approve.sourceFunction

/-- Project the prototype's allowance observation from the exact state at the loaded program. -/
example (spender amount : Word) (h : Heap) :
    ∃ after, BodyInvokes Sol.Main.program (Approve.body Sol.Main.program) [] h
      [addressValue spender, uintValue amount] (.bool true) after ∧
      Evm.sload (allowanceSlot (Evm.caller h.evm) spender) after.evm = amount := by
  obtain ⟨after, ran, final, _⟩ :=
    approve_returns (Program.Extends.refl _) _ spender amount h.evm rfl h rfl
  exact ⟨after, ran, by simp [final]⟩

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p)
include ext

example (amount : Word) (h : Heap) (clean : AddressClean (owner h.evm))
    (slots : balanceSlot (owner h.evm) ≠ supplySlot)
    (bal : AddFits (balanceOf h.evm (owner h.evm)) amount) (supply : AddFits (totalSupply h.evm) amount) :
    ∃ after, BodyInvokes p (Mint.body p) [] h [uintValue amount] .unit after ∧
      balanceOf after.evm (owner h.evm) = (balanceOf h.evm (owner h.evm)).add amount ∧
      totalSupply after.evm = (totalSupply h.evm).add amount := by
  obtain ⟨after, ran, final, _⟩ := mint_returns ext amount h.evm clean slots bal supply h rfl
  exact ⟨after, ran, final ▸ balanceOf_mint h.evm amount slots, final ▸ supply_mint h.evm amount⟩

example (c dst amount : Word) (h : Heap) (caller : Evm.caller h.evm = c) (slots : balanceSlot c ≠ balanceSlot dst)
    (bal : SubFits (balanceOf h.evm c) amount) (room : AddFits (balanceOf h.evm dst) amount) :
    ∃ after, BodyInvokes p (Transfer.body p) [] h
      [addressValue c, addressValue dst, uintValue amount] (.bool true) after ∧
      balanceOf after.evm c = (balanceOf h.evm c).sub amount ∧
      balanceOf after.evm dst = (balanceOf h.evm dst).add amount := by
  obtain ⟨after, ran, final, _⟩ := transferFrom_holder ext c dst amount h.evm caller slots bal room h rfl
  exact ⟨after, ran, final ▸ balances_transfer h.evm c dst amount slots⟩

example (src dst c amount : Word) (h : Heap) (caller : Evm.caller h.evm = c) (other : src ≠ c)
    (slots : balanceSlot src ≠ balanceSlot dst)
    (srcKey : allowanceSlot src c ≠ balanceSlot src) (dstKey : allowanceSlot src c ≠ balanceSlot dst)
    (finite : allowanceOf h.evm src c ≠ Word.maximum) (limit : SubFits (allowanceOf h.evm src c) amount)
    (bal : SubFits (balanceOf h.evm src) amount) (room : AddFits (balanceOf h.evm dst) amount) :
    ∃ after, BodyInvokes p (Transfer.body p) [] h
      [addressValue src, addressValue dst, uintValue amount] (.bool true) after ∧
      balanceOf after.evm src = (balanceOf h.evm src).sub amount ∧
      balanceOf after.evm dst = (balanceOf h.evm dst).add amount ∧
      allowanceOf after.evm src c = (allowanceOf h.evm src c).sub amount := by
  obtain ⟨after, ran, final, _⟩ := transferFrom_allowed ext src dst c amount h.evm caller
    other slots srcKey dstKey finite limit bal room h rfl
  obtain ⟨left, right⟩ := balances_allowed h.evm src dst c amount slots
  exact ⟨after, ran, final ▸ left, final ▸ right, final ▸ allowance_allowed h.evm src dst c amount srcKey dstKey⟩

example (src dst amount : Word) (h : Heap) (low : balanceOf h.evm src < amount) :
    let args := [addressValue src, addressValue dst, uintValue amount]
    let call := invokeBody p (Transfer.body p) [] args
    (∃ why after, BodyFaults p (Transfer.body p) [] h args why after ∧
      revertData? why = some (Evm.wordBytes insufficientBalance) ∧
      call.outcome h = some (.error (.fault why), after)) ∧ (∀ v after, ¬ call.Returns h v after) := by
  obtain ⟨why, after, fault, bytes, found⟩ := transferFrom_insufficient ext src dst amount h.evm low h rfl
  have eq := EvalM.faults_iff_outcome.mp found
  refine ⟨⟨why, after, fault, bytes, eq⟩, ?_⟩
  intro _ _ success
  have ok := EvalM.returns_iff_outcome.mp success
  rw [eq] at ok
  simp at ok


/-- The source-balance require can pass while the destination addition panics with Panic(0x11). -/
example (dst amount : Word) (s : Evm.State) (slots : balanceSlot (Evm.caller s) ≠ balanceSlot dst)
    (bal : SubFits (balanceOf s (Evm.caller s)) amount) (overflow : ¬ AddFits (balanceOf s dst) amount) :
    Reverts p (Transfer.body p) [] [addressValue (Evm.caller s), addressValue dst, uintValue amount] s
      (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot] at distinct bal overflow
  solcore_run Transfer [StdLaws.checkedResult, checkedState, bal, overflow]

omit ext
section
open Determinism
local instance : FormAdmission := .withFaults

/-- All successes from the same admitted heap agree even on the final private cells. -/
example (h : Heap) (hp : heapOK h) (spender amount : Word) :
    let body := Approve.body Sol.Main.program
    let args := [addressValue spender, uintValue amount]
    ∃ k, BodyInvokes Sol.Main.program body [] h args (.bool true) k ∧
      k.evm = afterApprove h.evm (Evm.caller h.evm) spender amount ∧
      (∀ v k', BodyInvokes Sol.Main.program body [] h args v k' → v = .bool true ∧ k' = k) ∧
      (∀ reason k', ¬ BodyFaults Sol.Main.program body [] h args reason k') := by
  have frame := function_frame Sol.Main.faultCatalog.bodies
    (functionInstance?_sound (Approve.instance_eq _ (.refl _)))
  obtain ⟨k, found, state, every, safe⟩ := returns_every_heap Sol.Main.faultCatalog frame rfl
    (approve_returns (.refl _) _ spender amount h.evm rfl) rfl hp
  exact ⟨k, invokeBody_invokes found, state, every, safe⟩
end

end MiniERC20
