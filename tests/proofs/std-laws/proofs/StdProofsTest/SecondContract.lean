import StdProofs
import Sol.Main

/-! A second contract using std, the module `ownable` of `Sol.Main`: a field, a method, a key
type it declares and a selector composed from its name dictionary (moved from solcore-lean's
`Tactic/Test/SecondContract.lean`). -/

namespace Solcore.Prove.StdProofsTest.SecondContract
open StdLaws SourceSemantics Dynamic Eval

solcore_field Sol.Main.ownable.Ownable.contract["owner"] as Owner, ownerSlot
solcore_prepare Sol.Main.ownable.Ownable.contract["getOwner"] as GetOwner

/-- At this std `address(w)` checks its word, so the owner slot must hold a clean address. -/
theorem getOwner_framed {p : Program} (ext : Sol.Main.program.Extends p) (h : Heap)
    (clean : AddressClean (h.evm.storage ownerSlot)) :
    CallOutcome (applyFunction p GetOwner.instantiation [] []) h (.ok (addressValue (h.evm.storage ownerSlot))) h.evm := by
  solcore_run GetOwner [guardedResult, guardedState, AddressClean, clean]

theorem getOwner_returns {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State)
    (clean : AddressClean (s.storage ownerSlot)) :
    Returns p (GetOwner.body p) [] [] s (addressValue (s.storage ownerSlot)) s := by
  apply returns_of_outcome
  rintro ⟨cells,_⟩ rfl
  rw [← applyFunction_of_instance (GetOwner.instance_eq p ext)]
  exact ⟨_,getOwner_framed ext _ clean,rfl⟩

#print axioms getOwner_returns

-- A key type declared by this document is admitted in the extended catalog.
solcore_size_mapping (.nominal Sol.Main.ownable.DispatchNameTy_Ownable_getOwner.id []) .word
  as LocalKeyMap in Sol.Main.program
#print axioms LocalKeyMap.law

-- The name dictionary comes from this contract and composes with std's empty argument fields.
solcore_sig_leaf Sol.Main.ownable.«impl#SigString<DispatchNameTy_Ownable_getOwner>» as OwnerName
  in Sol.Main.program := "getOwner"
solcore_selector OwnerName FieldsUnit as OwnerSelector in Sol.Main.program at
  [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], addressTy, .function .unit addressTy]

#guard (methodSelector OwnerName.bytes FieldsUnit.bytes).val == 0x893d20e8
#print axioms OwnerSelector.law
end Solcore.Prove.StdProofsTest.SecondContract
