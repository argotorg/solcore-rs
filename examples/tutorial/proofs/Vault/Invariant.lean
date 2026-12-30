import Vault.Methods

/-! A vault that starts capped stays capped through successful deposits and withdrawals.
Each call may come from any caller and starts with the storage the previous call left.
On each call the caller's deposit slot must differ from the total and cap slots.
The constructor's body, derived by `solcore_outcomes`, leaves a capped vault on storage whose
total is zero. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws
open Core (Word)

/-- The total held is at most the cap. -/
def Capped (s : Evm.State) : Prop := totalOf s ≤ capOf s

/-- The caller's deposit slot differs from the cap slot. -/
abbrev DepositNotCap (s : Evm.State) : Prop := depositSlot (Evm.caller s) ≠ capSlot

/-- One successful `deposit` or `withdraw` by any caller, entered at `e` with the storage of `s`. -/
inductive Step : Evm.State → Evm.State → Prop
  | deposit (s e : Evm.State) (amount : Word) (same : e.storage = s.storage)
      (notCap : DepositNotCap e) (apart : depositSlot (Evm.caller e) ≠ totalSlot)
      (fits : AddFits (totalOf e) amount) (capped : (totalOf e).add amount ≤ capOf e)
      (room : AddFits (depositOf e (Evm.caller e)) amount) :
      Step s (afterDeposit e (Evm.caller e) amount)
  | withdraw (s e : Evm.State) (amount : Word) (same : e.storage = s.storage)
      (notCap : DepositNotCap e) (apart : depositSlot (Evm.caller e) ≠ totalSlot)
      (covered : amount ≤ depositOf e (Evm.caller e)) (fits : SubFits (totalOf e) amount) :
      Step s (afterWithdraw e (Evm.caller e) amount)

/-- A successful deposit with any call record `c` is a step from `s`, even if the caller changes. -/
theorem Step.deposit_with_call (s : Evm.State) (c : Evm.Call) (amount : Word) :
    let e := { s with call := c }
    DepositNotCap e → depositSlot (Evm.caller e) ≠ totalSlot →
    AddFits (totalOf e) amount → (totalOf e).add amount ≤ capOf e →
    AddFits (depositOf e (Evm.caller e)) amount →
    Step s (afterDeposit e (Evm.caller e) amount) :=
  Step.deposit s { s with call := c } amount rfl

/-- The states reached from `start` by successful steps. -/
inductive Reachable (start : Evm.State) : Evm.State → Prop
  | start : Reachable start start
  | step {s s' : Evm.State} : Reachable start s → Step s s' → Reachable start s'

/-- Each step runs a method body from an entry state with the preceding state's storage. -/
theorem Step.runs {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p) {s s' : Evm.State}
    (step : Step s s') : ∃ (e : Evm.State) (amount : Word), e.storage = s.storage ∧
      (Returns p (Deposit.body p) [] [uintValue amount] e .unit s' ∨
       Returns p (Withdraw.body p) [] [uintValue amount] e .unit s') := by
  cases step with
  | deposit e amount same _ apart fits capped room =>
    exact ⟨e, amount, same, .inl (deposit_returns ext amount e apart fits capped room)⟩
  | withdraw e amount same _ apart covered fits =>
    exact ⟨e, amount, same, .inr (withdraw_returns ext amount e apart covered fits)⟩

/-- The cap and the total are different fields. -/
theorem cap_ne_total : capSlot ≠ totalSlot := by decide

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

/-- The cap bound depends only on storage. -/
theorem Capped.of_storage_eq {s e : Evm.State} (same : e.storage = s.storage) (inv : Capped s) :
    Capped e := by
  unfold Capped totalOf capOf
  rw [same]
  exact inv

/-- A vault that starts capped stays capped through successful steps by any caller. -/
theorem capped_reachable {start s : Evm.State} (init : Capped start) (reach : Reachable start s) :
    Capped s := by
  induction reach with
  | start => exact init
  | step _ step inv =>
    cases step with
    | deposit e amount _ notCap _ _ capped _ => exact deposit_keeps e amount notCap capped
    | withdraw e amount same notCap _ _ fits =>
      exact withdraw_keeps e amount notCap (Capped.of_storage_eq same inv) fits

/-! `capped_reachable` starts from a capped vault, and the constructor makes one. -/

solcore_outcomes Sol.Main.main.Vault.constructor.definition as Construct

/-- The constructor's body writes the cap and nothing else, so on storage whose total is zero it
leaves the vault capped. -/
theorem constructed_capped (s : Evm.State) (fresh : totalOf s = Word.zero) :
    Capped (Construct.final s) := by
  unfold Capped Construct.final totalOf capOf at *
  rw [storage_same, storage_other _ _ _ _ (Ne.symm cap_ne_total), fresh]
  decide

/-- Every state reached from the one the constructor's body leaves is capped. -/
theorem capped_after_constructor {s s' : Evm.State} (fresh : totalOf s = Word.zero)
    (reach : Reachable (Construct.final s) s') : Capped s' :=
  capped_reachable (constructed_capped s fresh) reach

end Vault
