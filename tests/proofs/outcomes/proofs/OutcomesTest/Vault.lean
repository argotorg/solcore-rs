import StdProofs
import Sol.Main

/-! The tutorial's Vault (`src/vault.sol`): the outcomes `solcore_outcomes` finds for each
method, and the results of the tutorial's `Vault/Methods.lean`, restated with its definitions and
proved from the derived ones. `withdraw_returns` takes `Apart`, the contract's premise, in place of
the hand premise `depositSlot (Evm.caller s) ≠ totalSlot`: the premise implies that one (by
`solcore_apart`, below), not conversely. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.vault.Vault.contract["cap"] as Cap, capSlot
solcore_field Sol.Main.vault.Vault.contract["total"] as Total, totalSlot
solcore_field Sol.Main.vault.Vault.contract["deposits"] as Deposits, depositsSlot

solcore_apart Sol.Main.vault.Vault.contract as Apart
solcore_outcomes Sol.Main.vault.Vault.contract["deposit"] as Deposit
solcore_outcomes Sol.Main.vault.Vault.contract["withdraw"] as Withdraw
solcore_outcomes Sol.Main.vault.Vault.contract["totalDeposits"] as TotalDeposits

/-! The tutorial's definitions, as `Vault/Methods.lean` has them. -/

def capOf (s : Evm.State) : Word := s.storage capSlot
def totalOf (s : Evm.State) : Word := s.storage totalSlot
def depositSlot (who : Word) : Word := mapSlot depositsSlot who
def depositOf (s : Evm.State) (who : Word) : Word := s.storage (depositSlot who)

def capExceeded : Word := Word.ofNatModulo 0xa4875a49
def insufficientDeposit : Word := Word.ofNatModulo 0x0e1eddda

def afterDeposit (s : Evm.State) (who amount : Word) : Evm.State :=
  Evm.sstore totalSlot ((totalOf s).add amount)
    (Evm.sstore (depositSlot who) ((depositOf s who).add amount) (hashMemory depositsSlot who s))

def afterWithdraw (s : Evm.State) (who amount : Word) : Evm.State :=
  Evm.sstore totalSlot ((totalOf s).sub amount)
    (Evm.sstore (depositSlot who) ((depositOf s who).sub amount) (hashMemory depositsSlot who s))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! The tutorial's six results, each as `Vault/Methods.lean` states it unless said, each the
application of a derived result. -/

/-- The derived result implies it: it does not take the slot fact. -/
theorem deposit_returns (amount : Word) (s : Evm.State)
    (_apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) amount) :
    Returns p (Deposit.body p) [] [uintValue amount] s .unit (afterDeposit s (Evm.caller s) amount) :=
  Deposit.returns ext amount s fits capped room

/-- Equal to the derived one. -/
theorem deposit_overflow (amount : Word) (s : Evm.State) (over : ¬ AddFits (totalOf s) amount) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) :=
  Deposit.reverts_1 ext amount s over

/-- Equal to the derived one. -/
theorem deposit_past_cap (amount : Word) (s : Evm.State) (fits : AddFits (totalOf s) amount)
    (past : ¬ (totalOf s).add amount ≤ capOf s) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (errorBytes capExceeded) :=
  Deposit.reverts_2 ext amount s fits past

/-- Not the hand result as written: the derived result takes `Apart [(depositsSlot, Evm.caller s)]`
where the hand one takes `depositSlot (Evm.caller s) ≠ totalSlot`, a weaker premise, which this
one implies (below). -/
theorem withdraw_returns (amount : Word) (s : Evm.State) (apart : Apart [(depositsSlot, Evm.caller s)])
    (covered : amount ≤ depositOf s (Evm.caller s)) (fits : SubFits (totalOf s) amount) :
    Returns p (Withdraw.body p) [] [uintValue amount] s .unit (afterWithdraw s (Evm.caller s) amount) :=
  Withdraw.returns ext amount s apart covered fits

/-- The derived result implies it: its condition is `¬amount ≤ depositOf s (Evm.caller s)`. -/
theorem withdraw_low (amount : Word) (s : Evm.State) (low : depositOf s (Evm.caller s) < amount) :
    Reverts p (Withdraw.body p) [] [uintValue amount] s (errorBytes insufficientDeposit) :=
  Withdraw.reverts_1 ext amount s (Fin.not_le.mpr low)

/-- Equal to the derived one. -/
theorem totalDeposits_returns (s : Evm.State) :
    Returns p (TotalDeposits.body p) [] [] s (uintValue (totalOf s)) s :=
  TotalDeposits.returns ext s

/-! Two paths the tutorial does not state: the deposit's own addition overflows, and the total's
subtraction does (`Deposit.reverts_3`, `Withdraw.reverts_2`). -/

example (amount : Word) (s : Evm.State) (fits : AddFits (totalOf s) amount)
    (capped : (totalOf s).add amount ≤ capOf s) (over : ¬ AddFits (depositOf s (Evm.caller s)) amount) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) :=
  Deposit.reverts_3 ext amount s fits capped over

example (amount : Word) (s : Evm.State) (apart : Apart [(depositsSlot, Evm.caller s)])
    (covered : amount ≤ depositOf s (Evm.caller s)) (low : ¬ SubFits (totalOf s) amount) :
    Reverts p (Withdraw.body p) [] [uintValue amount] s (panicBytes arithmeticCode) :=
  Withdraw.reverts_2 ext amount s apart covered low

end

/-- The premise gives the hand result's slot fact. -/
example (s : Evm.State) (apart : Apart [(depositsSlot, Evm.caller s)]) :
    depositSlot (Evm.caller s) ≠ totalSlot := by
  unfold depositSlot
  solcore_apart

/-! A derived final state opens by name here, where it is derived: `rw` and `simp only` find its
equation, as they do for `afterDeposit`. -/

example (amount : Word) (s : Evm.State) :
    Deposit.final s amount = afterDeposit s (Evm.caller s) amount := by
  rw [Deposit.final]
  rfl

example (amount : Word) (s : Evm.State) :
    (Withdraw.final s amount).storage totalSlot = (totalOf s).sub amount := by
  simp only [Withdraw.final]
  exact storage_same ..

end Vault
