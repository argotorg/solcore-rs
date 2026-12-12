import StdProofs.StorageGeneric.Unit
import StdProofs.StorageGeneric.Generator

/-! `std/StorageGeneric.sol`: `CanStore`, `CanWrite`, `StorageType` and `StorageSize` at `()`, pairs
and `sum`, the derived storage impls of a data type, and `storeGeneric`/`loadGeneric`.

- `StorageGeneric/Unit.lean`: the laws at `()`, and the values the other laws are stated in.
- `StorageGeneric/Generator.lean`: the commands that prepare the impls at a type a project names and
  prove their laws from its parts' (`solcore_storage_generic`, `solcore_storage_derived`,
  `solcore_storage_type_laws`, `solcore_storage_generic_fns`). `StorageSize` at a `sum` is
  `solcore_size_sum`'s (`Instances.lean`).

std stores no pair or `sum` of its own, so its generic impls have laws only at the types a command
is run for. The three below give each of them a law in std, at a pair holding an `Option`-like sum
(a tag test and an address check), so that std's coverage counts them; a project runs the commands
at its own types. -/

namespace Solcore.Prove.StdLaws
open StdTypes

-- `CanStore` and `CanWrite` at a pair and at a `sum`: `UintAndOption.Load.law`,
-- `UintAndOption.Write.law_inl`, ….
solcore_storage_generic at (TypeSystem.Ty.product uintTy (sumType addressTy TypeSystem.Ty.unit))
  as UintAndOption

-- `StorageType` at a pair and at a `sum`: `WordAndOption.TypeLoad.law`, `WordAndOption.TypeStore.law_inl`, ….
solcore_storage_type_laws at (TypeSystem.Ty.product wordTy (sumType addressTy TypeSystem.Ty.unit))
  as WordAndOption

-- `StorageSize` at a `sum`: a tag word and the larger of a zero-slot and a one-slot payload.
solcore_size_sum SizeUnit SizeWord as UnitOrWord

end Solcore.Prove.StdLaws
