import StdProofs.StorageGeneric

/-! std's generic storage impls (`std/StorageGeneric.sol`) at a pair holding an `Option`-like sum:
a tag test and an address check. std stores no pair or `sum` of its own, so these bodies are under
the coverage list's `command` section, and a project runs the command at its own types, as here:
- `solcore_storage_generic`: `CanStore` and `CanWrite` (load, write, store) at the pair and the sum;
- `solcore_storage_type_laws`: `StorageType` (load, store) at the pair and the sum;
- `solcore_size_sum`: `StorageSize` at a `sum`. -/

namespace Solcore.Prove.StdProofsTest.TStorageGeneric
open StdLaws StdLaws.StdTypes SourceSemantics Dynamic Eval
open Core (Word)

solcore_storage_generic at (TypeSystem.Ty.product uintTy (sumType addressTy TypeSystem.Ty.unit))
  as UintAndOption

-- Writing `(x, inr(()))` writes `x` to the first slot and the tag 1 to the second.
example {p : Program} (ext : Sol.Std.program.Extends p) (k x : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAndOption.Write.body p) UintAndOption.Write.evidence
      [storedAt (TypeSystem.Ty.product uintTy (sumType addressTy TypeSystem.Ty.unit)) k,
        .product (uintValue x) (inrValue addressTy TypeSystem.Ty.unit .unit)]) h
      (.ok .unit) (Evm.sstore (k.add (Word.ofNatModulo 1)) (Word.ofNatModulo 1) (Evm.sstore k x h.evm)) :=
  UintAndOption.Write.law_inr ext k x h

#print axioms UintAndOption.Load.law
#print axioms UintAndOption.Write.law_inl
#print axioms UintAndOption.Store.law_inr

solcore_storage_type_laws at (TypeSystem.Ty.product wordTy (sumType addressTy TypeSystem.Ty.unit))
  as WordAndOption

-- `StorageType`'s store takes the raw slot word.
example {p : Program} (ext : Sol.Std.program.Extends p) (k x : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordAndOption.TypeStore.body p) WordAndOption.TypeStore.evidence
      [.word k, .product (.word x) (inrValue addressTy TypeSystem.Ty.unit .unit)]) h
      (.ok .unit) (Evm.sstore (k.add (Word.ofNatModulo 1)) (Word.ofNatModulo 1) (Evm.sstore k x h.evm)) :=
  WordAndOption.TypeStore.law_inr ext k x h

#print axioms WordAndOption.TypeLoad.law
#print axioms WordAndOption.TypeStore.law_inl

-- `sum<(), word>` takes a tag word and the larger payload: 1 + max 0 1 slots.
solcore_size_sum SizeUnit SizeWord as UnitOrWord

example {p : Program} (ext : Sol.Std.program.Extends p) (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (UnitOrWord.body p) UnitOrWord.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm :=
  UnitOrWord.law ext proxy h

#print axioms UnitOrWord.law

end Solcore.Prove.StdProofsTest.TStorageGeneric
