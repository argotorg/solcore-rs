import Vault.Methods
import StdProofs.Entry

/-! Entry theorems: what a transaction to the deployed contract does. `solcore_prepare_entry`
certifies the contract's runtime (the memory guard, the selector, the dispatch and each method's
ABI codec); `solcore_entry` lifts a method's result through its row, given the method's law. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare_entry Sol.Main.main.Vault.contract as VaultEntry

/-- `deposit` leaves the free memory pointer, so the unit result's encoding has room. -/
@[solcore_entry_memory] theorem freePtr_afterDeposit (s : Evm.State) (who amount : Word) :
    freePtr (afterDeposit s who amount) = freePtr s := by
  simp only [afterDeposit, freePtr_sstore, freePtr_hashMemory]

-- Each result theorem, with the law it came from.
solcore_entry_frame deposit_returns using deposit_law
solcore_entry_frame withdraw_low using withdraw_low_law
solcore_entry_frame totalDeposits_returns using totalDeposits_law

solcore_entry VaultEntry["deposit"] using deposit_returns as deposit_entry
solcore_entry VaultEntry["withdraw"] using withdraw_low as withdraw_low_entry
solcore_entry VaultEntry["totalDeposits"] using totalDeposits_returns as totalDeposits_entry

/-- A transaction calling `deposit(amount)` with no value, under `deposit_returns`'s premises,
returns empty output and ends in `afterDeposit` (after the entry's memory guard). -/
example (amount : Word) (s : Evm.State) (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (fits : AddFits (totalOf s) amount) (capped : (totalOf s).add amount ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) amount)
    (wire : s.call.calldata = callBytes VaultEntry.Methods.deposit.word [amount])
    (zero : Evm.callvalue s = Word.zero) :
    EntryOutputs Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) amount)) :=
  deposit_entry amount s apart fits capped room wire zero

/-- The total in that final state is the old total plus `amount`: the memory guard and the
result's encoding leave storage as it is. -/
example (amount : Word) (s : Evm.State) :
    totalOf (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) amount)) =
      (totalOf s).add amount := by
  simp only [totalOf, storage_unitEncoded, afterDeposit, storage_same, storage_entryMemory]

/-- Every call that selects `deposit` and holds its argument takes the amount from byte 4.
The bytes after the argument do not affect the result. -/
example (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (header : s.call.calldata.take 4 = VaultEntry.Methods.deposit.wire)
    (zero : Evm.callvalue s = Word.zero) (full : 36 ≤ s.call.calldata.length)
    (apart : depositSlot (Evm.caller s) ≠ totalSlot)
    (totalFits : AddFits (totalOf s) (wordAt s 4))
    (capped : (totalOf s).add (wordAt s 4) ≤ capOf s)
    (room : AddFits (depositOf s (Evm.caller s)) (wordAt s 4)) :
    EntryOutputs Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (afterDeposit (entryMemory s) (Evm.caller s) (wordAt s 4))) :=
  deposit_entry.reads s fits header zero full apart totalFits capped room

/-- The selector is `deposit(uint256)`'s. -/
example : VaultEntry.Methods.deposit.word = Word.ofNatModulo 0xb6b55f25 := by decide

end Vault
