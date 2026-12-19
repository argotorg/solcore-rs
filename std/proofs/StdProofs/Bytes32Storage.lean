import StdProofs.Storage
import StdProofs.Events
import StdProofs.Reps

/-! `bytes32` in storage, as `uint256` in `Storage`: its size; `StorageType`'s store and the
reference's write, store (with the caller's `CanWrite` evidence) and copy, each one
`solcore_derive`; and the two loads, written out, which return the slot's word as a `bytes32`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open StdTypes

set_option quotPrecheck false
local notation "canWriteBytes32" =>
  implEvidence Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>».signature [] []

solcore_storage_rep at bytes32Ty as RepStorageBytes32

solcore_derive Sol.Std.std.«impl#StorageSize<bytes32>».size.definition as Bytes32Size
  | (proxy : Value) => [proxy] yields (.ok (.word (Word.ofNatModulo 1))) leaving id

solcore_derive Sol.Std.std.«impl#StorageType<bytes32>».store.definition as StoreTypeBytes32
  | (k v : Word) => [.word k, RepBytes32.encode v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>».write.definition as WriteBytes32
  | (k v : Word) => [storedAt bytes32Ty k, RepBytes32.encode v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanStore<storage(bytes32),bytes32>».store.definition as StoreBytes32
  with evidenceDictionary [canWriteBytes32]
  | (k v : Word) => [storedAt bytes32Ty k, RepBytes32.encode v] yields (.ok .unit) leaving (Evm.sstore k v)

-- `StorageCopy<bytes32>.copySlot(dst, src)` copies slot `src`'s word to slot `dst`.
solcore_derive Sol.Std.std.«impl#StorageCopy<bytes32>».copySlot.definition as CopyBytes32
  | (d s : Word) => [storedAt bytes32Ty d, storedAt bytes32Ty s] yields (.ok .unit)
    leaving (fun σ => Evm.sstore d (σ.storage s) σ)

solcore_prepare Sol.Std.std.«impl#StorageType<bytes32>».load.definition as TypeLoadBytes32
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bytes32),bytes32>».load.definition as LoadBytes32

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem TypeLoadBytes32.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadBytes32.body p) [] [.word k]) h
      (.ok (RepBytes32.encode (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadBytes32 [RepBytes32.encode, nominalWord]

@[solcore_law] theorem LoadBytes32.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadBytes32.body p) [] [storedAt bytes32Ty k]) h
      (.ok (RepBytes32.encode (h.evm.storage k))) h.evm := by
  solcore_run LoadBytes32
end

end Solcore.Prove.StdLaws
