import StdProofs
import Sol.Main

/-! `Guarded.add` checks `amount` with a string message. The run needs room to allocate
the message even on the path that returns. -/

open Solcore Solcore.Prove

namespace Guarded
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation)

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

end Guarded
