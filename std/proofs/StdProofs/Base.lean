import StdProofs.Base.Types
import StdProofs.Base.Words
import StdProofs.Base.Grow
import StdProofs.Base.Decoded
import StdProofs.Base.AtEntry
import StdProofs.Base.Runs

/-! The one statement of each fact std's proofs share, by what it needs:

- `Base.Types`: std's types in one form (`uintTy`, `StdTypes.bytesTy`, …) and the
  `solcore_constructed` simp set. `Values` imports it, so every file has it.
- `Base.Words`: `wordRead_fits`, `iszero_eq_flagWord`, `word_zero_mul` (over `Comparison`).
- `Base.Grow`: `storage_after_grow` (over `UnitDispatch`).
- `Base.Decoded`: `decodedResult_some/none`, `decodedState_some/none` (over `ABI/Decode`).
- `Base.AtEntry`: the admission, `std` and `catalog` of the `_every` theorems.
- `Base.Runs`: `Runs`, an outcome at any caller heap (the entry laws' and `ABI/Compose`'s).

A file imports the module it needs, not this one. A command that names a part of a label (`L.Law`
from `L`) uses solcore-lean's `Project.Entry.field`. -/
