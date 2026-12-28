import StdProofs
import Sol.Main

/-! `Guarded.add` checks `amount` with a string message. The run needs room to allocate
the message even on the path that returns. -/

open Solcore Solcore.Prove

namespace Guarded
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation)
open Evm.StringMemory (slots)

solcore_field Sol.Main.guarded.Guarded.contract["total"] as Total, totalSlot
solcore_prepare Sol.Main.guarded.Guarded.contract["add"] as NeedsMemory

-- The report shows the message's bytes as numbers.
/-- [Value.string [122, 101, 114, 111, 32, 97, 109, 111, 117, 110, 116]] -/
#guard_msgs (whitespace := lax, substring := true) in
solcore_outcomes NeedsMemory

-- It lists the instance the law is missing, with the room the message takes, and says how to
-- pass it.
/--
Solcore.Prove.StdLaws.errorFromString_free:
    an instance of FreeMemory h.evm ?n
    64 ≤ ?n
To go on, pass what the law needs. A proved fact goes in `using [...]`. A premise on the state the body starts in, which this report writes `h.evm`, goes in `assuming [fun s => ...]`, and so does an instance.
-/
#guard_msgs (whitespace := lax, substring := true) in
solcore_outcomes NeedsMemory

-- With just 32 bytes the instance is found, but the message needs 64.
/--
Solcore.Prove.StdLaws.errorFromString_free:
    64 ≤ 32
-/
#guard_msgs (whitespace := lax, substring := true) in
solcore_outcomes NeedsMemory assuming [fun s => FreeMemory s 32]

solcore_outcomes Sol.Main.guarded.Guarded.contract["add"] as Add assuming [fun s => FreeMemory s 64]

/-- "zero amount". -/
def zeroAmount : Evm.Bytes := [122, 101, 114, 111, 32, 97, 109, 111, 117, 110, 116]

example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (zero : amount = Word.zero) :
    Reverts p (Add.body p) [] [uintValue amount] s zeroAmount :=
  Add.reverts_2 ext amount s free zero

example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (nonzero : amount ≠ Word.zero)
    (room : s.storage totalSlot ≤ (s.storage totalSlot).add amount) :
    Returns p (Add.body p) [] [uintValue amount] s .unit (Add.final s amount) :=
  Add.returns ext amount s free nonzero room

example (amount : Word) (s : Evm.State) :
    Add.final s amount =
      stringAllocation zeroAmount (freePtr s) (Evm.sstore totalSlot ((s.storage totalSlot).add amount) s) := rfl

-- The second premise decides the addition's check. The split on `amount` still starts at `c1`.
/-- info: 2 paths in -/
#guard_msgs (substring := true) in
solcore_outcomes? Sol.Main.guarded.Guarded.contract["add"] as AddWithRoom
  assuming [fun s => FreeMemory s 64, fun s => s.storage totalSlot ≤ (s.storage totalSlot).add amount]

example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (h : Heap)
    (free : FreeMemory h.evm 64) (room : h.evm.storage totalSlot ≤ (h.evm.storage totalSlot).add amount)
    (nonzero : amount ≠ Word.zero) :
    CallOutcome (applyFunction p AddWithRoom.instantiation [] [uintValue amount]) h
      (.ok .unit) (AddWithRoom.final h.evm amount) :=
  AddWithRoom.returns_law ext amount h (premise1 := free) (premise2 := room) (c1 := nonzero)

-- The guard supplies the message's 64 bytes and, on a return, another 32 for the unit result.
solcore_prepare_entry Sol.Main.guarded.Guarded.contract as GuardedEntry
solcore_entry_frame Add.returns using Add.returns_law
solcore_entry_frame Add.reverts_2 using Add.reverts_2_law
solcore_entry GuardedEntry["add"] using Add.returns as add_entry
solcore_entry GuardedEntry["add"] using Add.reverts_2 as add_zero_entry

example : ∀ (amount : Word) (s : Evm.State),
    amount ≠ Word.zero →
    s.storage totalSlot ≤ (s.storage totalSlot).add amount →
    s.call.calldata = callBytes GuardedEntry.Methods.add.word [amount] →
    Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (Add.final (entryMemory s) amount)) :=
  add_entry

example : ∀ (amount : Word) (s : Evm.State),
    amount = Word.zero →
    s.call.calldata = callBytes GuardedEntry.Methods.add.word [amount] →
    Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s zeroAmount :=
  add_zero_entry

-- A statement can give the message as text: `messageBytes` is its bytes, and the derived
-- theorems prove it. Another text is not accepted.
example : messageBytes "zero amount" = zeroAmount := rfl

example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (zero : amount = Word.zero) :
    Reverts p (Add.body p) [] [uintValue amount] s (messageBytes "zero amount") :=
  Add.reverts_2 ext amount s free zero

example : ∀ (amount : Word) (s : Evm.State),
    amount = Word.zero →
    s.call.calldata = callBytes GuardedEntry.Methods.add.word [amount] →
    Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      (messageBytes "zero amount") :=
  add_zero_entry

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (zero : amount = Word.zero) :
    Reverts p (Add.body p) [] [uintValue amount] s (messageBytes "zero amounts") :=
  Add.reverts_2 ext amount s free zero

-- The command names a premise it cannot show at the entry state. Memory is not empty there:
-- the guard has written the free pointer.
def EmptyMemory (s : Evm.State) : Prop := s.memorySize = 0

theorem add_zero_empty {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (_empty : EmptyMemory s) (zero : amount = Word.zero) :
    Reverts p (Add.body p) [] [uintValue amount] s zeroAmount :=
  Add.reverts_2 ext amount s free zero

solcore_entry_frame add_zero_empty using Add.reverts_2_law

/--
error: could not prove a method premise at entry. Write a lemma tagged `@[solcore_entry_premise]` that proves
  EmptyMemory (entryMemory s)
-/
#guard_msgs (whitespace := lax) in
solcore_entry GuardedEntry["add"] using add_zero_empty as add_zero_empty_entry

section

-- The guard's `entry_free` proves the field. To prove `MessageRoom` the search has to use the
-- tagged lemma, whose bound reaches the recursion limit with an equation in the context.
private structure MessageRoom (s : Evm.State) : Prop where
  free : FreeMemory s 64

private theorem entry_message_room (s : Evm.State)
    (room : decide (entryPtrMax + 64 < Core.wordModulus) = true) : MessageRoom (entryMemory s) :=
  ⟨entry_free s (of_decide_eq_true room)⟩

attribute [local solcore_entry_premise] entry_message_room

private theorem add_zero_room {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word)
    (s : Evm.State) (room : MessageRoom s) (zero : amount = Word.zero) :
    Reverts p (Add.body p) [] [uintValue amount] s zeroAmount :=
  Add.reverts_2 ext amount s room.free zero

solcore_entry_frame add_zero_room using Add.reverts_2_law

/--
error: could not prove a method premise at entry. Write a lemma tagged `@[solcore_entry_premise]` that proves
  MessageRoom (entryMemory s)
-/
#guard_msgs (whitespace := lax) in
solcore_entry GuardedEntry["add"] using add_zero_room as add_zero_room_entry

end

-- A final state the command cannot open keeps the result's room as a premise, and the command
-- says how to drop it.
noncomputable def addFinal (s : Evm.State) (amount : Word) : Evm.State := Add.final s amount

theorem add_folded {p : Program} (ext : Sol.Main.program.Extends p) (amount : Word) (s : Evm.State)
    (free : FreeMemory s 64) (nonzero : amount ≠ Word.zero)
    (room : s.storage totalSlot ≤ (s.storage totalSlot).add amount) :
    Returns p (Add.body p) [] [uintValue amount] s .unit (addFinal s amount) :=
  Add.returns ext amount s free nonzero room

solcore_entry_frame add_folded using Add.returns_law

/--
info: the result's encoding needs room in memory, and this was not shown:
  OutputSpace 32 (addFinal (entryMemory s) amount)
The entry theorem takes it as the premise `outputSpace`. If the method leaves the free pointer unchanged, prove `freePtr (addFinal s ..) = freePtr s` and tag the lemma `@[solcore_entry_memory]`. If the method writes messages, give an instance `Allocated (addFinal s ..) s c`, where `c` is the number of bytes they take.
-/
#guard_msgs (whitespace := lax) in
solcore_entry GuardedEntry["add"] using add_folded as add_folded_room

-- With the instance the advice names, the entry theorem takes no room.
instance (s : Evm.State) (amount : Word) : Allocated (addFinal s amount) s 64 :=
  inferInstanceAs (Allocated (stringAllocation zeroAmount (freePtr s)
    (Evm.sstore totalSlot ((s.storage totalSlot).add amount) s)) s (32 * (1 + slots zeroAmount)))

solcore_entry GuardedEntry["add"] using add_folded as add_folded_entry

example : ∀ (amount : Word) (s : Evm.State),
    amount ≠ Word.zero →
    s.storage totalSlot ≤ (s.storage totalSlot).add amount →
    s.call.calldata = callBytes GuardedEntry.Methods.add.word [amount] →
    Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s []
      (unitEncoded (addFinal (entryMemory s) amount)) :=
  add_folded_entry

-- A method with a message and a one-word result: the entry theorem takes no room for the result
-- either.
solcore_outcomes Sol.Main.guarded.Guarded.contract["addThenTotal"] as AddTotal
  assuming [fun s => FreeMemory s 64]
solcore_entry_frame AddTotal.returns using AddTotal.returns_law
solcore_entry GuardedEntry["addThenTotal"] using AddTotal.returns as addThenTotal_entry

example : ∀ (amount : Word) (s : Evm.State),
    amount ≠ Word.zero →
    s.storage totalSlot ≤ (s.storage totalSlot).add amount →
    s.call.calldata = callBytes GuardedEntry.Methods.addThenTotal.word [amount] →
    Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (((entryMemory s).storage totalSlot).add amount))
      (wordEncoded (AddTotal.final (entryMemory s) amount)
        (((entryMemory s).storage totalSlot).add amount)) :=
  addThenTotal_entry

-- `revertWithError` at a string message takes the same premise, and its entry theorem takes none.
solcore_outcomes Sol.Main.guarded.Guarded.contract["close"] as Close
  assuming [fun s => FreeMemory s 64]

/-- "closed". -/
def closed : Evm.Bytes := [99, 108, 111, 115, 101, 100]

example {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State) (free : FreeMemory s 64) :
    Reverts p (Close.body p) [] [] s closed :=
  Close.reverts_1 ext s free

solcore_entry_frame Close.reverts_1 using Close.reverts_1_law
solcore_entry GuardedEntry["close"] using Close.reverts_1 as close_entry

example : ∀ (s : Evm.State),
    s.call.calldata = callBytes GuardedEntry.Methods.close.word [] →
    Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s closed :=
  close_entry

-- A method that passes two messages needs the room of both. With the room of one the run stops
-- at the second message, and the report shows the bound.
solcore_prepare Sol.Main.guarded.Guarded.contract["addChecked"] as TwoMessages

/--
Solcore.Prove.StdLaws.errorFromString_free:
    128 ≤ 64
-/
#guard_msgs (whitespace := lax, substring := true) in
solcore_outcomes TwoMessages assuming [fun s => FreeMemory s 64]

solcore_outcomes Sol.Main.guarded.Guarded.contract["addChecked"] as Checked
  assuming [fun s => FreeMemory s 128]

/-- "above the limit". -/
def aboveLimit : Evm.Bytes :=
  [97, 98, 111, 118, 101, 32, 116, 104, 101, 32, 108, 105, 109, 105, 116]

example {p : Program} (ext : Sol.Main.program.Extends p) (amount limit : Word) (s : Evm.State)
    (free : FreeMemory s 128) (nonzero : amount ≠ Word.zero) (above : ¬amount ≤ limit) :
    Reverts p (Checked.body p) [] [uintValue amount, uintValue limit] s aboveLimit :=
  Checked.reverts_1 ext amount limit s free nonzero above

solcore_entry_frame Checked.returns using Checked.returns_law
solcore_entry_frame Checked.reverts_1 using Checked.reverts_1_law
solcore_entry GuardedEntry["addChecked"] using Checked.returns as addChecked_entry
solcore_entry GuardedEntry["addChecked"] using Checked.reverts_1 as addChecked_above_entry

example : ∀ (amount limit : Word) (s : Evm.State),
    amount ≠ Word.zero →
    amount ≤ limit →
    s.storage totalSlot ≤ (s.storage totalSlot).add amount →
    s.call.calldata = callBytes GuardedEntry.Methods.addChecked.word [amount, limit] →
    Evm.callvalue s = Word.zero →
    EntryOutputs Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (((entryMemory s).storage totalSlot).add amount))
      (wordEncoded (Checked.final (entryMemory s) amount limit)
        (((entryMemory s).storage totalSlot).add amount)) :=
  addChecked_entry

example : ∀ (amount limit : Word) (s : Evm.State),
    amount ≠ Word.zero →
    ¬amount ≤ limit →
    s.call.calldata = callBytes GuardedEntry.Methods.addChecked.word [amount, limit] →
    Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      aboveLimit :=
  addChecked_above_entry

-- More room than the messages take is accepted, and the entry theorem states none.
solcore_outcomes Sol.Main.guarded.Guarded.contract["addChecked"] as Roomy
  assuming [fun s => FreeMemory s 4096]
solcore_entry_frame Roomy.reverts_1 using Roomy.reverts_1_law
solcore_entry GuardedEntry["addChecked"] using Roomy.reverts_1 as roomy_above_entry

example : ∀ (amount limit : Word) (s : Evm.State),
    amount ≠ Word.zero →
    ¬amount ≤ limit →
    s.call.calldata = callBytes GuardedEntry.Methods.addChecked.word [amount, limit] →
    Evm.callvalue s = Word.zero →
    EntryRevertsExact Sol.Main.program (GuardedEntry.Runtime.body Sol.Main.program) [] [] s
      aboveLimit :=
  roomy_above_entry

end Guarded
