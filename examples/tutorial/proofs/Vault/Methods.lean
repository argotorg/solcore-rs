import StdProofs
import Sol.Main

/-! What each method of `Vault` (`src/main.sol`) does: one law per outcome, each proved by one
`solcore_run` over the method's body with std's laws, and one result per law, by
`solcore_project`. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

-- The fields' storage slots, read from the loaded contract.
solcore_field Sol.Main.main.Vault.contract["cap"] as Cap, capSlot
solcore_field Sol.Main.main.Vault.contract["total"] as Total, totalSlot
solcore_field Sol.Main.main.Vault.contract["deposits"] as Deposits, depositsSlot

-- The methods' bodies, prepared for `solcore_run`.
solcore_prepare Sol.Main.main.Vault.contract["deposit"] as Deposit
solcore_prepare Sol.Main.main.Vault.contract["withdraw"] as Withdraw
solcore_prepare Sol.Main.main.Vault.contract["totalDeposits"] as TotalDeposits

/-! The contract's state, as the theorems read it. -/

def capOf (s : Evm.State) : Word := s.storage capSlot
def totalOf (s : Evm.State) : Word := s.storage totalSlot
def depositSlot (who : Word) : Word := mapSlot depositsSlot who
def depositOf (s : Evm.State) (who : Word) : Word := s.storage (depositSlot who)

/-- `CapExceeded()`. -/
def capExceeded : Word := Word.ofNatModulo 0xa4875a49
/-- `InsufficientDeposit()`. -/
def insufficientDeposit : Word := Word.ofNatModulo 0x0e1eddda

/-- After `deposit(amount)` by `who`: the deposit, then the total, over the mapping's hash. -/
def afterDeposit (s : Evm.State) (who amount : Word) : Evm.State :=
  Evm.sstore totalSlot ((totalOf s).add amount)
    (Evm.sstore (depositSlot who) ((depositOf s who).add amount) (hashMemory depositsSlot who s))

/-- After `withdraw(amount)` by `who`. -/
def afterWithdraw (s : Evm.State) (who amount : Word) : Evm.State :=
  Evm.sstore totalSlot ((totalOf s).sub amount)
    (Evm.sstore (depositSlot who) ((depositOf s who).sub amount) (hashMemory depositsSlot who s))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! Laws: each method's outcome from any heap `h`, as a `CallOutcome`. -/

theorem deposit_law (amount : Word) (h : Heap)
    (apart : depositSlot (Evm.caller h.evm) ≠ totalSlot)
    (fits : AddFits (totalOf h.evm) amount) (capped : (totalOf h.evm).add amount ≤ capOf h.evm)
    (room : AddFits (depositOf h.evm (Evm.caller h.evm)) amount) :
    CallOutcome (applyFunction p Deposit.instantiation [] [uintValue amount]) h
      (.ok .unit) (afterDeposit h.evm (Evm.caller h.evm) amount) := by
  have distinct := Ne.symm apart
  simp only [totalOf, capOf, depositOf, depositSlot] at distinct fits capped room
  solcore_run Deposit [afterDeposit, totalOf, depositOf, depositSlot, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, fits, capped, room]

theorem deposit_overflow_law (amount : Word) (h : Heap) (over : ¬ AddFits (totalOf h.evm) amount) :
    CallOutcome (applyFunction p Deposit.instantiation [] [uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  simp only [totalOf] at over
  solcore_run Deposit [StdLaws.checkedResult, checkedState, over]

theorem deposit_cap_law (amount : Word) (h : Heap) (fits : AddFits (totalOf h.evm) amount)
    (past : ¬ (totalOf h.evm).add amount ≤ capOf h.evm) :
    CallOutcome (applyFunction p Deposit.instantiation [] [uintValue amount]) h
      (.error (.fault (.halted (.revert (errorBytes capExceeded))))) (errorState capExceeded h.evm) := by
  simp only [totalOf, capOf] at fits past
  solcore_run Deposit [StdLaws.checkedResult, checkedState, guardedResult, guardedState, capExceeded,
    fits, past]

theorem withdraw_law (amount : Word) (h : Heap)
    (apart : depositSlot (Evm.caller h.evm) ≠ totalSlot)
    (covered : amount ≤ depositOf h.evm (Evm.caller h.evm)) (fits : SubFits (totalOf h.evm) amount) :
    CallOutcome (applyFunction p Withdraw.instantiation [] [uintValue amount]) h
      (.ok .unit) (afterWithdraw h.evm (Evm.caller h.evm) amount) := by
  have distinct := Ne.symm apart
  simp only [totalOf, depositOf, depositSlot] at distinct covered fits
  solcore_run Withdraw [afterWithdraw, totalOf, depositOf, depositSlot, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, covered, fits]

theorem withdraw_low_law (amount : Word) (h : Heap)
    (low : depositOf h.evm (Evm.caller h.evm) < amount) :
    CallOutcome (applyFunction p Withdraw.instantiation [] [uintValue amount]) h
      (.error (.fault (.halted (.revert (errorBytes insufficientDeposit)))))
      (errorState insufficientDeposit (hashMemory depositsSlot (Evm.caller h.evm) h.evm)) := by
  have lacks := Fin.not_le.mpr low
  simp only [depositOf, depositSlot] at lacks
  solcore_run Withdraw [guardedResult, guardedState, insufficientDeposit, lacks]

theorem totalDeposits_law (h : Heap) :
    CallOutcome (applyFunction p TotalDeposits.instantiation [] []) h
      (.ok (uintValue (totalOf h.evm))) h.evm := by
  solcore_run TotalDeposits [totalOf]

/-! Results: the same outcomes from every heap whose EVM state is `s`. -/

theorem deposit_returns (amount : Word) (s : Evm.State)
    (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) amount) :
    Returns p (Deposit.body p) [] [uintValue amount] s .unit (afterDeposit s (Evm.caller s) amount) := by
  solcore_project Deposit [deposit_law ext]

theorem deposit_overflow (amount : Word) (s : Evm.State) (over : ¬ AddFits (totalOf s) amount) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) := by
  solcore_project Deposit [deposit_overflow_law ext]

theorem deposit_past_cap (amount : Word) (s : Evm.State) (fits : AddFits (totalOf s) amount)
    (past : ¬ (totalOf s).add amount ≤ capOf s) :
    Reverts p (Deposit.body p) [] [uintValue amount] s (errorBytes capExceeded) := by
  solcore_project Deposit [deposit_cap_law ext]

theorem withdraw_returns (amount : Word) (s : Evm.State)
    (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (covered : amount ≤ depositOf s (Evm.caller s)) (fits : SubFits (totalOf s) amount) :
    Returns p (Withdraw.body p) [] [uintValue amount] s .unit (afterWithdraw s (Evm.caller s) amount) := by
  solcore_project Withdraw [withdraw_law ext]

theorem withdraw_low (amount : Word) (s : Evm.State) (low : depositOf s (Evm.caller s) < amount) :
    Reverts p (Withdraw.body p) [] [uintValue amount] s (errorBytes insufficientDeposit) := by
  solcore_project Withdraw [withdraw_low_law ext]

theorem totalDeposits_returns (s : Evm.State) :
    Returns p (TotalDeposits.body p) [] [] s (uintValue (totalOf s)) s := by
  solcore_project TotalDeposits [totalDeposits_law ext]

end

end Vault
