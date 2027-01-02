import EntryCodecsTest.Entry
import EntryCodecsTest.StringArgument

/-! The cases of one call, the exact reverts used in the split, and a storage property
of every call to `Payments`. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare_entry Sol.Main.main.Payments.contract as PaymentsEntry
solcore_prepare_entry Sol.Main.main.GuardedFallback.contract as GuardedEntry
solcore_prepare_entry Sol.Main.main.PayableFallback.contract as PayableEntry

solcore_entry_cases MixedEntry as mixed_cases
solcore_entry_cases WordsEntry as words_cases
solcore_entry_cases MeasuredEntry as measured_cases
solcore_entry_cases PaymentsEntry as payments_cases
solcore_entry_cases GuardedEntry as guarded_cases
solcore_entry_cases PayableEntry as payable_cases

/-- `mixed` skips word 1, `six` skips word 5, and `pair` takes a tuple. -/
example : (s : Evm.State) → (fits : s.call.calldata.length < Core.wordModulus) →
    {Q : TerminalObservation → Prop} → (reverted : ∀ bytes : Evm.Bytes, Q (.revert bytes)) →
    (mixed : (header : s.call.calldata.take 4 = MixedEntry.Methods.mixed.wire) →
      (zero : Evm.callvalue s = Word.zero) → (full : 100 ≤ s.call.calldata.length) →
      (clean0 : BoolClean (wordAt s 4)) → (clean2 : I16Clean (wordAt s 68)) →
      ∃ obs, EntryTerminal Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    (six : (header : s.call.calldata.take 4 = MixedEntry.Methods.six.wire) →
      (zero : Evm.callvalue s = Word.zero) → (full : 196 ≤ s.call.calldata.length) →
      (clean0 : BoolClean (wordAt s 4)) → (clean1 : U8Clean (wordAt s 36)) →
      (clean2 : AddressClean (wordAt s 68)) → (clean3 : Bytes4Padded (wordAt s 100)) →
      (clean4 : I64Clean (wordAt s 132)) →
      ∃ obs, EntryTerminal Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    (pair : (header : s.call.calldata.take 4 = MixedEntry.Methods.pair.wire) →
      (zero : Evm.callvalue s = Word.zero) →
      ∃ obs, EntryTerminal Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    ∃ obs, EntryTerminal Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs :=
  mixed_cases

/-- A string argument also leaves the whole selected call to the user. -/
example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    ∀ {Q : TerminalObservation → Prop}, (∀ bytes : Evm.Bytes, Q (.revert bytes)) →
    (s.call.calldata.take 4 = MeasuredEntry.Methods.measure.wire → Evm.callvalue s = Word.zero →
      ∃ obs, EntryTerminal Sol.Main.program (MeasuredEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    ∃ obs, EntryTerminal Sol.Main.program (MeasuredEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs :=
  measured_cases

/-- `echo` takes value. `open`, named like a keyword of Lean, takes no arguments and rejects value. -/
example : (s : Evm.State) → (fits : s.call.calldata.length < Core.wordModulus) →
    {Q : TerminalObservation → Prop} → (reverted : ∀ bytes : Evm.Bytes, Q (.revert bytes)) →
    (echo : (header : s.call.calldata.take 4 = PaymentsEntry.Methods.echo.wire) →
      (full : 36 ≤ s.call.calldata.length) → (clean0 : BoolClean (wordAt s 4)) →
      ∃ obs, EntryTerminal Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    («open» : (header : s.call.calldata.take 4 = PaymentsEntry.Methods.«open».wire) →
      (zero : Evm.callvalue s = Word.zero) →
      ∃ obs, EntryTerminal Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    ∃ obs, EntryTerminal Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs :=
  payments_cases

/-- `fits` names the length bound and `fits_` the first method, so the second gets `fits__`. -/
example : (s : Evm.State) → (fits : s.call.calldata.length < Core.wordModulus) →
    {Q : TerminalObservation → Prop} → (reverted : ∀ bytes : Evm.Bytes, Q (.revert bytes)) →
    (fits_ : (header : s.call.calldata.take 4 = GuardedEntry.Methods.fits_.wire) →
      (zero : Evm.callvalue s = Word.zero) →
      ∃ obs, EntryTerminal Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    (fits__ : (header : s.call.calldata.take 4 = GuardedEntry.Methods.fits.wire) →
      (zero : Evm.callvalue s = Word.zero) → (full : 68 ≤ s.call.calldata.length) →
      (clean0 : AddressClean (wordAt s 4)) → (clean1 : AddressClean (wordAt s 36)) →
      ∃ obs, EntryTerminal Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    (fallback : (miss : Misses GuardedEntry.rows s) → (zero : Evm.callvalue s = Word.zero) →
      ∃ obs, EntryTerminal Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    ∃ obs, EntryTerminal Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs :=
  guarded_cases

/-- A payable fallback with no methods covers every call, with or without value. -/
example : (s : Evm.State) → (fits : s.call.calldata.length < Core.wordModulus) →
    {Q : TerminalObservation → Prop} → (reverted : ∀ bytes : Evm.Bytes, Q (.revert bytes)) →
    (fallback : (miss : Misses PayableEntry.rows s) →
      ∃ obs, EntryTerminal Sol.Main.program (PayableEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs) →
    ∃ obs, EntryTerminal Sol.Main.program (PayableEntry.Runtime.body Sol.Main.program) [] [] s obs ∧ Q obs :=
  payable_cases

-- The types alone do not check binder names.
run_cmd
  let guarded := (← Lean.getConstInfo ``guarded_cases).type
  unless guarded.getForallBinderNames == [`s, `fits, `Q, `reverted, `fits_, `fits__, `fallback] do
    throwError "unexpected case names in guarded_cases"
  let mixed := (← Lean.getConstInfo ``mixed_cases).type
  let first := (mixed.getForallBodyMaxDepth 4).bindingDomain!.consumeMData
  unless first.getForallBinderNames == [`header, `zero, `full, `clean0, `clean2] do
    throwError "unexpected premises for mixed"
  let env ← Lean.getEnv
  for name in [``words_cases ++ `b32.short, ``words_cases ++ `who.at0, ``payments_cases ++ `echo.at0] do
    unless env.contains name do throwError "{name} is missing"
  for name in [``words_cases ++ `b32.at0, ``mixed_cases ++ `mixed.at1, ``mixed_cases ++ `pair.short,
      ``measured_cases ++ `measure.short, ``payments_cases ++ `echo.paid, ``payments_cases ++ `«open».short,
      ``guarded_cases ++ `unmatched, ``payable_cases ++ `unmatched, ``payable_cases ++ `unmatched_paid] do
    if env.contains name then throwError "{name} was not expected"

/-! ## Exact reverts -/

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = PaymentsEntry.Methods.«open».wire → Evm.callvalue s ≠ Word.zero →
    EntryRevertsExact Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s nonpayableBytes :=
  payments_cases.«open».paid

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = PaymentsEntry.Methods.echo.wire → s.call.calldata.length < 36 →
    EntryRevertsExact Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes truncatedSelector) :=
  payments_cases.echo.short

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = MixedEntry.Methods.mixed.wire → Evm.callvalue s = Word.zero →
    100 ≤ s.call.calldata.length → BoolClean (wordAt s 4) → ¬ I16Clean (wordAt s 68) →
    EntryRevertsExact Sol.Main.program (MixedEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes dirtyInteger) :=
  mixed_cases.mixed.at2

/-- Either dirty address gives the same error, whatever the other word holds. -/
example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    s.call.calldata.take 4 = GuardedEntry.Methods.fits.wire → Evm.callvalue s = Word.zero →
    68 ≤ s.call.calldata.length → ¬ AddressClean (wordAt s 36) →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      (errorBytes dirtyAddressSelector) :=
  guarded_cases.fits.at1

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    Misses PaymentsEntry.rows s → Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s defaultFallbackBytes :=
  payments_cases.unmatched

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    Misses PaymentsEntry.rows s → Evm.callvalue s ≠ Word.zero →
    EntryRevertsExact Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s nonpayableBytes :=
  payments_cases.unmatched_paid

example : ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus →
    Misses GuardedEntry.rows s → Evm.callvalue s ≠ Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s nonpayableBytes :=
  guarded_cases.unmatched_paid

/-! ## Every call to `Payments` -/

solcore_outcomes Sol.Main.main.Payments.contract["echo"] as Echo
solcore_outcomes Sol.Main.main.Payments.contract["open"] as Open
solcore_entry_frame Echo.returns using Echo.returns_law
solcore_entry_frame Open.returns using Open.returns_law
solcore_entry PaymentsEntry["echo"] using Echo.returns as echo_entry
solcore_entry PaymentsEntry["open"] using Open.returns as open_entry

def KeepsStorage (s : Evm.State) : TerminalObservation → Prop
  | .revert _ => True
  | .output _ final => final.storage = s.storage
  | .stop _ => False

/-- Every call ends, either reverting or returning with all storage unchanged. -/
theorem every_payment (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus) :
    ∃ obs, EntryTerminal Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) [] [] s obs ∧
      KeepsStorage s obs := by
  apply payments_cases s fits
  case reverted => exact fun _ => True.intro
  case echo =>
    intro header full clean0
    refine ⟨_, echo_entry.reads s fits header full clean0, ?_⟩
    rw [KeepsStorage, storage_wordEncoded, Echo.final, storage_entryMemory]
  case «open» =>
    intro header zero
    refine ⟨_, open_entry.reads s fits header zero, ?_⟩
    rw [KeepsStorage, storage_wordEncoded, Open.final, storage_entryMemory]

/-- Any number of calls to `Payments` leave its storage unchanged. -/
theorem payments_keep_storage {start now : Word → Word} (calls : PaymentsEntry.Calls start now) :
    now = start := by
  refine Calls.preserved (I := fun storage => storage = start) calls (Eq.refl start) ?_
  intro s same fits
  obtain ⟨obs, entry, keeps⟩ := every_payment s fits
  refine ⟨obs, entry, ?_⟩
  cases obs with
  | output _ _ =>
    rw [KeepsStorage] at keeps
    rw [storageAfter_output, keeps, same]
  | revert _ => rw [storageAfter_revert, same]
  | stop _ => exact False.elim keeps

example : PaymentsEntry.CallLeaves =
    CallLeaves Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) := rfl

example : PaymentsEntry.OneCall =
    OneCall Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) := rfl

example : PaymentsEntry.Calls =
    Calls Sol.Main.program (PaymentsEntry.Runtime.body Sol.Main.program) := rfl

/-- error: MissingEntry is not the label of a prepared entry -/
#guard_msgs in
solcore_entry_cases MissingEntry as missing_cases

/-- error: mixed_cases is already declared -/
#guard_msgs in
solcore_entry_cases MixedEntry as mixed_cases

end EntryCodecsTest
