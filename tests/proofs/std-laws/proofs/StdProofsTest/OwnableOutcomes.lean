import StdProofsTest.SecondContract

/-! The search splits the read of `owner` on `AddressClean` and derives both outcomes of `getOwner`. -/

namespace Solcore.Prove.StdProofsTest.OwnableOutcomes
open StdLaws SourceSemantics Dynamic Eval
open StdProofsTest.SecondContract (ownerSlot)

solcore_outcomes Sol.Main.ownable.Ownable.contract["getOwner"] as GetOwner

example {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State)
    (c1 : AddressClean (s.storage ownerSlot)) :
    Returns p (GetOwner.body p) [] [] s (addressValue (s.storage ownerSlot)) (GetOwner.final s) :=
  GetOwner.returns ext s c1

example {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State)
    (c1 : ¬ AddressClean (s.storage ownerSlot)) :
    Reverts p (GetOwner.body p) [] [] s [124, 192, 79, 167] :=
  GetOwner.reverts_1 ext s c1

end Solcore.Prove.StdProofsTest.OwnableOutcomes
