import StdProofs.Storage
import StdProofs.Events

/-! `bytes32` in storage, as `uint256` in `Storage`: its size; `StorageType`'s store and the
reference's write, store (with the caller's `CanWrite` evidence) and copy, each one
`solcore_derive`; and the two loads, written out, which return the slot's word as a `bytes32`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open StdTypes

set_option quotPrecheck false
local notation "canWriteBytes32" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>».signature [] []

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
  solcore_run TypeLoadBytes32 [RepBytes32.encode, wrapped]

@[solcore_law] theorem LoadBytes32.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadBytes32.body p) [] [storedAt bytes32Ty k]) h
      (.ok (RepBytes32.encode (h.evm.storage k))) h.evm := by
  solcore_run LoadBytes32
end

/-! The laws' names before plan V, kept until V10. -/

@[deprecated Bytes32Size.law (since := "2026-12-12")]
theorem sizeBytes32_law : type_of% @Bytes32Size.law := @Bytes32Size.law
@[deprecated StoreTypeBytes32.law (since := "2026-12-12")]
theorem storeTypeBytes32_law : type_of% @StoreTypeBytes32.law := @StoreTypeBytes32.law
@[deprecated WriteBytes32.law (since := "2026-12-12")]
theorem writeBytes32_law : type_of% @WriteBytes32.law := @WriteBytes32.law
@[deprecated StoreBytes32.law (since := "2026-12-12")]
theorem storeBytes32_law : type_of% @StoreBytes32.law := @StoreBytes32.law
@[deprecated CopyBytes32.law (since := "2026-12-12")]
theorem copyBytes32_law : type_of% @CopyBytes32.law := @CopyBytes32.law
@[deprecated TypeLoadBytes32.law (since := "2026-12-12")]
theorem typeLoadBytes32_law : type_of% @TypeLoadBytes32.law := @TypeLoadBytes32.law
@[deprecated LoadBytes32.law (since := "2026-12-12")]
theorem loadBytes32_law : type_of% @LoadBytes32.law := @LoadBytes32.law

end Solcore.Prove.StdLaws
