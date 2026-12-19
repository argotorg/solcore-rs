import Vault.Methods

/-! An invariant over two methods: the total held never passes the cap. `deposit` checks the new
total against the cap before it writes it, and `withdraw` only lowers the total, so every state
reached from a capped state by successful deposits and withdrawals is capped. A step is a method
theorem's final state under that theorem's premises. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws
open Core (Word)

/-- The total held is at most the cap. -/
def Capped (s : Evm.State) : Prop := totalOf s ≤ capOf s

/-- One successful call of `deposit` or `withdraw`: the premises and final state of
`deposit_returns` or `withdraw_returns`. -/
inductive Step : Evm.State → Evm.State → Prop
  | deposit (s : Evm.State) (amount : Word) (apart : depositSlot (Evm.caller s) ≠ totalSlot)
      (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
      (room : AddFits (depositOf s (Evm.caller s)) amount) :
      Step s (afterDeposit s (Evm.caller s) amount)
  | withdraw (s : Evm.State) (amount : Word) (apart : depositSlot (Evm.caller s) ≠ totalSlot)
      (covered : amount ≤ depositOf s (Evm.caller s)) (fits : SubFits (totalOf s) amount) :
      Step s (afterWithdraw s (Evm.caller s) amount)

/-- The states reached from `start` by successful steps. -/
inductive Reachable (start : Evm.State) : Evm.State → Prop
  | start : Reachable start start
  | step {s s' : Evm.State} : Reachable start s → Step s s' → Reachable start s'

/-- Each step is a run of the contract's method from its state. -/
theorem Step.runs {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p) {s s' : Evm.State}
    (step : Step s s') : ∃ amount,
      Returns p (Deposit.body p) [] [uintValue amount] s .unit s' ∨
      Returns p (Withdraw.body p) [] [uintValue amount] s .unit s' := by
  cases step with
  | deposit amount apart fits capped room =>
    exact ⟨amount, .inl (deposit_returns ext amount s apart fits capped room)⟩
  | withdraw amount apart covered fits =>
    exact ⟨amount, .inr (withdraw_returns ext amount s apart covered fits)⟩

/-- The cap and the total are different fields. -/
theorem cap_ne_total : capSlot ≠ totalSlot := by decide

/-- A deposit's slot is not the cap's, unless two Keccak hashes collide. -/
abbrev DepositNotCap (s : Evm.State) : Prop := depositSlot (Evm.caller s) ≠ capSlot

/-- `a - b` is at most `a` when it does not underflow. -/
theorem sub_le_self (a b : Word) (fits : SubFits a b) : a.sub b ≤ a := by
  have below : b.val ≤ a.val := fits
  have bound := a.isLt
  show (a - b).val ≤ a.val
  rw [Fin.sub_def]
  show (Core.wordModulus - b.val + a.val) % Core.wordModulus ≤ a.val
  rw [show Core.wordModulus - b.val + a.val = (a.val - b.val) + Core.wordModulus by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem deposit_keeps (s : Evm.State) (amount : Word) (apart : DepositNotCap s)
    (capped : (totalOf s).add amount ≤ capOf s) : Capped (afterDeposit s (Evm.caller s) amount) := by
  unfold Capped afterDeposit totalOf capOf
  rw [storage_same, storage_other _ _ _ _ cap_ne_total, storage_other _ _ _ _ (Ne.symm apart),
    storage_hashMemory]
  exact capped

theorem withdraw_keeps (s : Evm.State) (amount : Word) (apart : DepositNotCap s) (inv : Capped s)
    (fits : SubFits (totalOf s) amount) : Capped (afterWithdraw s (Evm.caller s) amount) := by
  unfold Capped afterWithdraw
  unfold totalOf capOf
  rw [storage_same, storage_other _ _ _ _ cap_ne_total, storage_other _ _ _ _ (Ne.symm apart),
    storage_hashMemory]
  exact Fin.le_trans (sub_le_self _ _ fits) inv

/-- The invariant: from a capped state, successful deposits and withdrawals keep the vault
capped, as long as no deposit's slot is the cap's. -/
theorem capped_reachable {start s : Evm.State} (init : Capped start) (reach : Reachable start s)
    (apart : ∀ t, Reachable start t → DepositNotCap t) : Capped s := by
  induction reach with
  | start => exact init
  | step before step inv =>
    cases step with
    | deposit amount _ _ capped _ => exact deposit_keeps _ amount (apart _ before) capped
    | withdraw amount _ _ fits => exact withdraw_keeps _ amount (apart _ before) inv fits

end Vault
