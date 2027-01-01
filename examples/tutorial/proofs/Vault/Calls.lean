import Vault.Invariant
import Vault.Entry
import Vault.Outcomes

/-! Whatever calls are made to the vault, and by whom, a capped vault stays capped.
`solcore_outcomes` derives every path of each method and `solcore_entry` lifts each path to a
theorem about a call. `solcore_entry_cases` splits one call into the cases left to prove: the
library proves the others (value sent to a method that is not payable, calldata too short for the
arguments, no method selected). `Calls.preserved` carries the bound through any number of
calls. -/

open Solcore Solcore.Prove

namespace Vault
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

-- Every path of `deposit` and `totalDeposits`. `Outcomes.lean` derives `withdraw`'s.
solcore_outcomes Deposit apart Apart
solcore_outcomes TotalDeposits

-- Each path's law, registered for `solcore_entry`.
solcore_entry_frame Deposit.returns using Deposit.returns_law
solcore_entry_frame Deposit.reverts_1 using Deposit.reverts_1_law
solcore_entry_frame Deposit.reverts_2 using Deposit.reverts_2_law
solcore_entry_frame Deposit.reverts_3 using Deposit.reverts_3_law
solcore_entry_frame Withdraw.returns using Withdraw.returns_law
solcore_entry_frame Withdraw.reverts_1 using Withdraw.reverts_1_law
solcore_entry_frame Withdraw.reverts_2 using Withdraw.reverts_2_law
solcore_entry_frame TotalDeposits.returns using TotalDeposits.returns_law

-- Each path as a theorem about a call. `name.reads` takes any calldata that holds the argument.
solcore_entry VaultEntry["deposit"] using Deposit.returns as deposit_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_1 as deposit_overflow_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_2 as deposit_past_cap_call
solcore_entry VaultEntry["deposit"] using Deposit.reverts_3 as deposit_entry_overflow_call
solcore_entry VaultEntry["withdraw"] using Withdraw.returns as withdraw_call
solcore_entry VaultEntry["withdraw"] using Withdraw.reverts_1 as withdraw_low_call
solcore_entry VaultEntry["withdraw"] using Withdraw.reverts_2 as withdraw_underflow_call
solcore_entry VaultEntry["totalDeposits"] using TotalDeposits.returns as totalDeposits_call

-- One call to the vault, as the cases left to prove: a revert, and each method with its
-- selector, no value and its argument present.
solcore_entry_cases VaultEntry as call_cases

/-- The cap bound, as a property of the contract's storage. -/
def CappedStorage (storage : Word → Word) : Prop := storage totalSlot ≤ storage capSlot

/-- `Capped` of `Invariant.lean` is the same bound, read from a state. -/
theorem Capped.storage {s : Evm.State} (capped : Capped s) : CappedStorage s.storage := capped

/-- A deposit slot is not the cap's. -/
theorem deposits_ne_cap {who : Word} (apart : Apart [(depositsSlot, who)]) :
    mapSlot depositsSlot who ≠ capSlot := by solcore_apart

/-- The total and the cap in the storage a returning `deposit` leaves. -/
theorem deposit_final_total (s : Evm.State) (amount : Word) :
    (Deposit.final s amount).storage totalSlot = (s.storage totalSlot).add amount := by
  rw [Deposit.final]
  exact storage_same ..

theorem deposit_final_cap (s : Evm.State) (amount : Word) (apart : Apart [(depositsSlot, Evm.caller s)]) :
    (Deposit.final s amount).storage capSlot = s.storage capSlot := by
  rw [Deposit.final, storage_other _ _ _ _ cap_ne_total,
    storage_other _ _ _ _ (Ne.symm (deposits_ne_cap apart)), storage_hashMemory]

/-- The total and the cap in the storage a returning `withdraw` leaves. -/
theorem withdraw_final_total (s : Evm.State) (amount : Word) :
    (Withdraw.final s amount).storage totalSlot = (s.storage totalSlot).sub amount := by
  rw [Withdraw.final]
  exact storage_same ..

theorem withdraw_final_cap (s : Evm.State) (amount : Word) (apart : Apart [(depositsSlot, Evm.caller s)]) :
    (Withdraw.final s amount).storage capSlot = s.storage capSlot := by
  rw [Withdraw.final, storage_other _ _ _ _ cap_ne_total,
    storage_other _ _ _ _ (Ne.symm (deposits_ne_cap apart)), storage_hashMemory]

/-- Every call to the vault ends, whatever its calldata, value and sender, and leaves a capped
vault capped. Each method's case splits on the conditions of its paths: one entry theorem covers
each side. -/
theorem call_keeps_cap (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
    (apart : Apart [(depositsSlot, Evm.caller s)]) (capped : CappedStorage s.storage) :
    ∃ obs, EntryTerminal Sol.Main.program (VaultEntry.Runtime.body Sol.Main.program) [] [] s obs ∧
      CappedStorage (storageAfter s.storage obs) := by
  apply call_cases s fits
  case reverted => intro bytes; exact capped
  case deposit =>
    intro header zero full
    by_cases sums : s.storage totalSlot ≤ (s.storage totalSlot).add (wordAt s 4)
    case neg => exact ⟨_, deposit_overflow_call.reads s fits header zero full sums, capped⟩
    by_cases within : (s.storage totalSlot).add (wordAt s 4) ≤ s.storage capSlot
    case neg => exact ⟨_, deposit_past_cap_call.reads s fits header zero full sums within, capped⟩
    by_cases room : s.storage (mapSlot depositsSlot (Evm.caller s)) ≤
        (s.storage (mapSlot depositsSlot (Evm.caller s))).add (wordAt s 4)
    case neg => exact ⟨_, deposit_entry_overflow_call.reads s fits header zero full sums within room, capped⟩
    refine ⟨_, deposit_call.reads s fits header zero full sums within room, ?_⟩
    rw [storageAfter_output]
    unfold CappedStorage
    rw [storage_unitEncoded, deposit_final_total, deposit_final_cap _ _ (caller_entryMemory s ▸ apart),
      storage_entryMemory]
    exact within
  case withdraw =>
    intro header zero full
    by_cases covered : wordAt s 4 ≤ s.storage (mapSlot depositsSlot (Evm.caller s))
    case neg => exact ⟨_, withdraw_low_call.reads s fits header zero full covered, capped⟩
    by_cases held : wordAt s 4 ≤ s.storage totalSlot
    case neg => exact ⟨_, withdraw_underflow_call.reads s fits header zero full apart covered held, capped⟩
    refine ⟨_, withdraw_call.reads s fits header zero full apart covered held, ?_⟩
    rw [storageAfter_output]
    unfold CappedStorage
    rw [storage_unitEncoded, withdraw_final_total, withdraw_final_cap _ _ (caller_entryMemory s ▸ apart),
      storage_entryMemory]
    exact Fin.le_trans (sub_le_self _ _ held) capped
  case totalDeposits =>
    intro header zero
    refine ⟨_, totalDeposits_call.reads s fits header zero, ?_⟩
    rw [storageAfter_output, storage_wordEncoded, TotalDeposits.final, storage_entryMemory]
    exact capped

/-- Whatever calls are made, and by whom, a capped vault stays capped. The premise on the hash is
stated once, for every address: the model's caller is always one (`caller_clean`). -/
theorem capped_after_calls {start now : Word → Word}
    (apart : ∀ who : Word, AddressClean who → Apart [(depositsSlot, who)])
    (init : CappedStorage start) (calls : VaultEntry.Calls start now) : CappedStorage now :=
  calls.preserved init fun s capped fits => call_keeps_cap s fits (apart _ (caller_clean s)) capped

/-- From the storage the constructor's body leaves on storage whose total is zero, any calls leave
a capped vault. -/
theorem capped_after_constructor_calls {s : Evm.State} {now : Word → Word}
    (apart : ∀ who : Word, AddressClean who → Apart [(depositsSlot, who)])
    (fresh : totalOf s = Word.zero) (calls : VaultEntry.Calls (Construct.final s).storage now) :
    CappedStorage now :=
  capped_after_calls apart (constructed_capped s fresh).storage calls

end Vault
