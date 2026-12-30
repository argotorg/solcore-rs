import StdProofs
import Sol.Main

/-! `Seeded` has a constructor with an argument and a check. A constructor is loaded as a function
of its own, `Sol.Main.seeded.Seeded.constructor.definition`, and `solcore_outcomes` derives its
paths as it does a method's. The statements are about the constructor's body. The creation code
around it is assembly that no command runs: the last command here stops at it. -/

open Solcore Solcore.Prove

namespace Seeded
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.seeded.Seeded.contract["owner"] as Owner, ownerSlot
solcore_field Sol.Main.seeded.Seeded.contract["limit"] as Limit, limitSlot

solcore_outcomes Sol.Main.seeded.Seeded.constructor.definition as Construct
  assuming [fun s => FreeMemory s 64]

example {p : Program} (ext : Sol.Main.program.Extends p) (initial : Word) (s : Evm.State)
    (free : FreeMemory s 64) (zero : initial = Word.zero) :
    Reverts p (Construct.body p) [] [uintValue initial] s (messageBytes "zero limit") :=
  Construct.reverts_1 ext initial s free zero

example {p : Program} (ext : Sol.Main.program.Extends p) (initial : Word) (s : Evm.State)
    (free : FreeMemory s 64) (nonzero : initial ≠ Word.zero) :
    Returns p (Construct.body p) [] [uintValue initial] s .unit (Construct.final s initial) :=
  Construct.returns ext initial s free nonzero

/-- After the body the owner is the caller and the limit is the argument. -/
example (initial : Word) (s : Evm.State) :
    (Construct.final s initial).storage ownerSlot = Evm.caller s ∧
      (Construct.final s initial).storage limitSlot = initial := by
  unfold Construct.final
  rw [storage_stringAllocation, storage_same, storage_other _ _ _ _ (by decide), storage_same]
  exact ⟨rfl, rfl⟩

-- The creation code is generated assembly.
/--
error: solcore_outcomes: the run stops at a term with no condition to split on
A run does not go through an assembly block.
-/
#guard_msgs (substring := true) in
solcore_outcomes Sol.Main.seeded.Seeded.«$solcore$constructor$start».definition as Start

end Seeded
