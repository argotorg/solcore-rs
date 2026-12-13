import StdProofs.StorageGeneric.Unit
import StdProofs.StorageGeneric.Generator

/-! `std/StorageGeneric.sol`: `CanStore`, `CanWrite`, `StorageType` and `StorageSize` at `()`, pairs
and `sum`, the derived storage impls of a data type, and `storeGeneric`/`loadGeneric`.

- `StorageGeneric/Unit.lean`: the laws at `()`, and the values the other laws are stated in.
- `StorageGeneric/Generator.lean`: the commands that prepare the impls at a type a project names and
  prove their laws from its parts' (`solcore_storage_generic`, `solcore_storage_derived`,
  `solcore_storage_type_laws`, `solcore_storage_generic_fns`). `StorageSize` at a `sum` is
  `solcore_size_sum`'s (`Instances.lean`).

std stores no pair or `sum` of its own, so its generic impls have laws only at the types a project
runs these commands for; std's coverage list names them under `command`, and the std-laws tests run
each command (`StdProofsTest/TStorageGeneric.lean`). -/
