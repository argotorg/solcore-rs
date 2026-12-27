import StdProofs
import Sol.Main

/-! `Registry` indexes a mapping from `uint256` to `address` and adds the literal `1` to
`count`. The mapping's laws and the forms of the literals come from std's proofs. -/

open Solcore Solcore.Prove

namespace Registry
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.registry.Registry.contract["count"] as Count, countSlot
solcore_field Sol.Main.registry.Registry.contract["ownerOf"] as Owners, ownersSlot

solcore_apart Sol.Main.registry.Registry.contract as Apart
solcore_outcomes Sol.Main.registry.Registry.contract["count"] as CountGetter
solcore_outcomes Sol.Main.registry.Registry.contract["ownerOf"] as OwnerGetter
solcore_outcomes Sol.Main.registry.Registry.contract["claim"] as Claim
solcore_outcomes Sol.Main.registry.Registry.contract["give"] as Give

example {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State) :
    Returns p (CountGetter.body p) [] [] s (uintValue (s.storage countSlot)) s :=
  CountGetter.returns ext s

/-- The owner is the word at the id's slot, read as an address. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (id : Word) (s : Evm.State)
    (clean : AddressClean (s.storage (mapSlot ownersSlot id))) :
    Returns p (OwnerGetter.body p) [] [uintValue id] s
      (addressValue (s.storage (mapSlot ownersSlot id))) (OwnerGetter.final s id) :=
  OwnerGetter.returns ext id s clean

/-- `count + 1` adds the word `1`: the path that returns takes the bound of that sum. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (id : Word) (s : Evm.State)
    (apart : Apart [(ownersSlot, id)]) (clean : AddressClean (s.storage (mapSlot ownersSlot id)))
    (unowned : s.storage (mapSlot ownersSlot id) = Word.zero)
    (room : s.storage countSlot ≤ (s.storage countSlot).add (Word.ofNatModulo 1)) :
    Returns p (Claim.body p) [] [uintValue id] s .unit (Claim.final s id) :=
  Claim.returns ext id s apart clean unowned room

/-- `give` compares the owner with the caller and `to` with `address(0)`. -/
example {p : Program} (ext : Sol.Main.program.Extends p) (id to : Word) (s : Evm.State)
    (clean : AddressClean (s.storage (mapSlot ownersSlot id)))
    (owner : s.storage (mapSlot ownersSlot id) = Evm.caller s) (zero : to = Word.zero) :
    Reverts p (Give.body p) [] [uintValue id, addressValue to] s [] :=
  Give.reverts_3 ext id to s clean owner zero

end Registry
