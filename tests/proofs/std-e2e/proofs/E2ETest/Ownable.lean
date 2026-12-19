import StdProofs
import Sol.Main

/-! `tests/e2e/ownable`, the module `ownable` of `Sol.Main`, proved with std's laws: `getOwner`
returns the owner field, and `changeOwner` stores its argument there when the caller is the owner
and reverts with `OwnableUnauthorizedAccount()` (0x12b0c500) otherwise. At this std `address(w)`
checks its word, so the owner slot must hold a clean address; the model's caller always is one
(`caller_clean`). The std-laws project proves the same contract's methods at its own copy. -/
namespace Solcore.Prove.E2ETest.Ownable
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)

solcore_field Sol.Main.ownable.Ownable.contract["owner"] as Owner, ownerSlot
solcore_prepare Sol.Main.ownable.Ownable.contract["getOwner"] as GetOwner
solcore_prepare Sol.Main.ownable.Ownable.contract["changeOwner"] as ChangeOwner
solcore_prepare Sol.Main.ownable.caller.definition as Caller

/-- `OwnableUnauthorizedAccount()`. -/
def unauthorized : Word := Word.ofNatModulo 0x12b0c500

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- The contract's `caller()` returns `address(res)`, which checks its word. -/
private theorem caller_law (h : Heap) : CallOutcome (applyFunction p Caller.instantiation [] []) h
    (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  have clean := caller_clean h.evm
  solcore_opcode Caller fuel 0 [nominalWord, guardedResult, guardedState, AddressClean, clean]

theorem getOwner_returns (s : Evm.State) (clean : AddressClean (s.storage ownerSlot)) :
    Returns p (GetOwner.body p) [] [] s (addressValue (s.storage ownerSlot)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run GetOwner [guardedResult, guardedState, AddressClean, clean]

theorem changeOwner_returns (next : Word) (s : Evm.State) (owner : Evm.caller s = s.storage ownerSlot) :
    Returns p (ChangeOwner.body p) [] [addressValue next] s .unit (Evm.sstore ownerSlot next s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have caller := caller_law ext
  have clean : AddressClean (h.evm.storage ownerSlot) := owner ▸ caller_clean h.evm
  solcore_run ChangeOwner [guardedResult, guardedState, AddressClean, clean, owner]

theorem changeOwner_reverts (next : Word) (s : Evm.State) (clean : AddressClean (s.storage ownerSlot))
    (other : Evm.caller s ≠ s.storage ownerSlot) :
    Reverts p (ChangeOwner.body p) [] [addressValue next] s (errorBytes unauthorized) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have caller := caller_law ext
  solcore_run ChangeOwner [guardedResult, guardedState, AddressClean, clean, other, unauthorized]

end
end Solcore.Prove.E2ETest.Ownable
