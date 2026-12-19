import VaultsTest.Engine

/-! composition/Vaults, the module `Vaults` of `Sol.Main`: each method theorem is one `solcore_run`
over std's laws and the engine's, with `FreeMemory s 128` the only memory premise, the room
`ecrecover` writes its input in. `depositFor`'s premises name the outside's reply to the recovery
through std's `ecrecoverReply` and `ecrecoverSigner`, at the state after `hash1` of the amount;
the mapping slot of the credited address is apart from `collected`, as the token tests assume of
their slots. -/

namespace Solcore.Prove.VaultsTest.Vaults
open StdLaws SourceSemantics Dynamic Eval Engine
open Core (Word)
open Tactic (nominalWord)

solcore_field Sol.Main.Vaults.VaultDirect.contract["balances"] as DirectBalances, directBalancesSlot
solcore_field Sol.Main.Vaults.VaultPremium.contract["balances"] as PremiumBalances, premiumBalancesSlot
solcore_field Sol.Main.Vaults.VaultGasless.contract["balances"] as GaslessBalances, gaslessBalancesSlot
solcore_field Sol.Main.Vaults.VaultGasless.contract["collected"] as Collected, collectedSlot
solcore_field Sol.Main.Vaults.VaultGasless.contract["flatFee"] as FlatFeeField, flatFeeSlot
solcore_prepare Sol.Main.Vaults.VaultDirect.contract["deposit"] as DirectDeposit
solcore_prepare Sol.Main.Vaults.VaultDirect.contract["balanceOf"] as DirectBalanceOf
solcore_prepare Sol.Main.Vaults.VaultPremium.contract["deposit"] as PremiumDeposit
solcore_prepare Sol.Main.Vaults.VaultGasless.contract["depositFor"] as DepositFor
solcore_prepare Sol.Main.Vaults.VaultGasless.contract["balanceOf"] as GaslessBalanceOf
solcore_prepare Sol.Main.Vaults.VaultGasless.contract["feesCollected"] as FeesCollected

/-- VaultPremium's credit: `BasisFee(30)` first, then `FlatFee(2)`. -/
def premiumCredit (amount : Word) : Word :=
  flatAfter (Word.ofNatModulo 2) (basisAfter (Word.ofNatModulo 30) amount)

/-- The digest `depositFor` signs: `hash1` of the amount's word. -/
def depositDigest (amount : Word) : Word := Evm.hashBytes (Evm.wordBytes amount)

/-- The address `depositFor` credits: what `ecrecover` reads back after `hash1` of the amount. -/
def depositSigner (amount v r sig : Word) (s : Evm.State) : Word :=
  ecrecoverSigner (depositDigest amount) v r sig (hashWordMemory amount s)

/-- The amount `depositFor` credits, after the stored flat fee. -/
def depositCredit (amount : Word) (s : Evm.State) : Word := flatAfter (s.storage flatFeeSlot) amount

/-- `depositFor`'s final state: the signer's balance raised by the credit, the fee added to
`collected`, over the memory `hash1`, `ecrecover` and the mapping's hash wrote. -/
def depositForState (amount v r sig : Word) (s : Evm.State) : Evm.State :=
  Evm.sstore collectedSlot ((s.storage collectedSlot).add (amount.sub (depositCredit amount s)))
    (Evm.sstore (mapSlot gaslessBalancesSlot (depositSigner amount v r sig s))
      ((s.storage (mapSlot gaslessBalancesSlot (depositSigner amount v r sig s))).add
        (depositCredit amount s))
      (hashMemory gaslessBalancesSlot (depositSigner amount v r sig s)
        (ecrecoverAfter (depositDigest amount) v r sig (hashWordMemory amount s))))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- VaultDirect: `deposit` raises the caller's balance by the amount. -/
theorem directDeposit_returns (amount : Word) (s : Evm.State)
    (room : AddFits (s.storage (mapSlot directBalancesSlot (Evm.caller s))) amount) :
    Returns p (DirectDeposit.body p) [] [uintValue amount] s .unit
      (Evm.sstore (mapSlot directBalancesSlot (Evm.caller s))
        ((s.storage (mapSlot directBalancesSlot (Evm.caller s))).add amount)
        (hashMemory directBalancesSlot (Evm.caller s) s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DirectDeposit [room, StdLaws.checkedResult, checkedState]

/-- Its checked `+` reverts with the arithmetic panic when the balance would overflow. -/
theorem directDeposit_overflow (amount : Word) (s : Evm.State)
    (over : ¬ AddFits (s.storage (mapSlot directBalancesSlot (Evm.caller s))) amount) :
    Reverts p (DirectDeposit.body p) [] [uintValue amount] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run DirectDeposit [over, StdLaws.checkedResult, checkedState]

/-- `balanceOf` returns the stored balance. -/
theorem directBalanceOf_returns (who : Word) (s : Evm.State) :
    Returns p (DirectBalanceOf.body p) [] [addressValue who] s
      (uintValue (s.storage (mapSlot directBalancesSlot who))) (hashMemory directBalancesSlot who s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run DirectBalanceOf

/-- VaultPremium: `deposit` raises the caller's balance by the amount after `BasisFee(30)`, then
`FlatFee(2)`. The code keeps the fee nowhere: the balance is the only write. -/
theorem premiumDeposit_returns (amount : Word) (s : Evm.State)
    (fits : MulFits amount (Word.ofNatModulo 30) Word.maximum)
    (room : AddFits (s.storage (mapSlot premiumBalancesSlot (Evm.caller s))) (premiumCredit amount)) :
    Returns p (PremiumDeposit.body p) [] [uintValue amount] s .unit
      (Evm.sstore (mapSlot premiumBalancesSlot (Evm.caller s))
        ((s.storage (mapSlot premiumBalancesSlot (Evm.caller s))).add (premiumCredit amount))
        (hashMemory premiumBalancesSlot (Evm.caller s) s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have small : (Word.ofNatModulo 30).val ≤ 10000 := by decide
  simp only [premiumCredit] at room
  solcore_run PremiumDeposit [fits, small, room, StdLaws.checkedResult, checkedState, uint_constructed]

/-- VaultGasless: a signature that recovers a nonzero address credits it with the amount after the
stored flat fee, and adds the fee to `collected`. -/
theorem depositFor_returns (amount v r sig : Word) (s : Evm.State) [FreeMemory s 128]
    (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply (depositDigest amount) v r sig (hashWordMemory amount s)).word ≠ Word.zero)
    (nonzero : depositSigner amount v r sig s ≠ Word.zero)
    (room : AddFits (s.storage (mapSlot gaslessBalancesSlot (depositSigner amount v r sig s)))
      (depositCredit amount s))
    (apart : mapSlot gaslessBalancesSlot (depositSigner amount v r sig s) ≠ collectedSlot)
    (fees : AddFits (s.storage collectedSlot) (amount.sub (depositCredit amount s))) :
    Returns p (DepositFor.body p) [] [uintValue amount, uintValue v, nominalWord Sol.Std.std.bytes32.id r,
      nominalWord Sol.Std.std.bytes32.id sig] s .unit (depositForState amount v r sig s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have le := flat_le (h.evm.storage flatFeeSlot) amount
  have distinct := Ne.symm apart
  simp only [depositSigner, depositCredit, depositDigest] at called nonzero room distinct fees
  solcore_run DepositFor [bound, called, nonzero, room, distinct, fees, le, bytes32_constructed,
    StdLaws.checkedResult, checkedState, depositForState, depositSigner, depositCredit, depositDigest]

/-- A signature whose recovery reads back the zero word reverts with `ecrecover`'s error. -/
theorem depositFor_zero (amount v r sig : Word) (s : Evm.State) [FreeMemory s 128]
    (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply (depositDigest amount) v r sig (hashWordMemory amount s)).word ≠ Word.zero)
    (zero : depositSigner amount v r sig s = Word.zero) :
    Reverts p (DepositFor.body p) [] [uintValue amount, uintValue v, nominalWord Sol.Std.std.bytes32.id r,
      nominalWord Sol.Std.std.bytes32.id sig] s (errorBytes recoverFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [depositSigner, depositDigest] at called zero
  solcore_run DepositFor [bound, called, zero, bytes32_constructed]

/-- A malleable `s` reverts with `ecrecover`'s error before the call. -/
theorem depositFor_malleable (amount v r sig : Word) (s : Evm.State) [FreeMemory s 128]
    (malleable : malleableBound < sig) :
    Reverts p (DepositFor.body p) [] [uintValue amount, uintValue v, nominalWord Sol.Std.std.bytes32.id r,
      nominalWord Sol.Std.std.bytes32.id sig] s (errorBytes malleableSignature) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have above : ¬ sig ≤ malleableBound := Fin.not_le.mpr malleable
  solcore_run DepositFor [above, bytes32_constructed]

/-- `balanceOf` returns the stored balance. -/
theorem gaslessBalanceOf_returns (who : Word) (s : Evm.State) :
    Returns p (GaslessBalanceOf.body p) [] [addressValue who] s
      (uintValue (s.storage (mapSlot gaslessBalancesSlot who))) (hashMemory gaslessBalancesSlot who s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run GaslessBalanceOf

/-- `feesCollected` returns the stored fees. -/
theorem feesCollected_returns (s : Evm.State) :
    Returns p (FeesCollected.body p) [] [] s (uintValue (s.storage collectedSlot)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run FeesCollected

end

#print axioms directDeposit_returns
#print axioms directDeposit_overflow
#print axioms directBalanceOf_returns
#print axioms premiumDeposit_returns
#print axioms depositFor_returns
#print axioms depositFor_zero
#print axioms depositFor_malleable
#print axioms gaslessBalanceOf_returns
#print axioms feesCollected_returns

end Solcore.Prove.VaultsTest.Vaults
