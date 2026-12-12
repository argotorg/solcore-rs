import StdProofs.Instances
import StdProofs.WordStorage
import StdProofs.Conversion

/-! `uint256`, `address` and `bool` in storage, and `StorageCopy.copySlot` at `word`, `uint256` and
`address`.

A write is one `solcore_derive` each: `StorageType.store`, `CanWrite.write`, `CanStore.store` and
`Assign.assign` write the value's word to the slot (`bool`: `frombool`'s 1 or 0). `CanStore.store`
and `Assign.assign` call `CanWrite.write`, so they run with the caller's evidence of
`storage<t>: CanWrite<t>`. A load's result reads the slot, so its law is written out: `uint256`
returns the slot's word; `address` calls the checking `address(w)`, so a slot whose word has a bit
above the low 160 reverts with `DirtyHigherBitsForAddress()`; `bool` is `tobool` of the word, which
checks nothing: every word other than 0 reads `true`. `copySlot` copies one slot's word. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open StdTypes

set_option quotPrecheck false
local notation "boolTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
local notation "canWriteUint" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>».signature [] []
local notation "canWriteAddress" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(address),address>».signature [] []
local notation "canWriteBool" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(bool),bool>».signature [] []

solcore_storage_rep at addressTy as RepStorageAddress
solcore_storage_rep at uintTy as RepStoredUint
solcore_storage_rep at boolTy as RepStorageBool

/-! `uint256` -/

solcore_derive Sol.Std.std.«impl#StorageType<uint256>».store.definition as StoreTypeUint
  | (k v : Word) => [.word k, uintValue v] yields (.ok .unit) leaving (Evm.sstore k v)

-- `CanWrite<storage<uint256>, uint256>.write(storage(k), v)` writes `v` to slot `k`.
solcore_derive Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>».write.definition as WriteUint
  | (k v : Word) => [storedAt uintTy k, uintValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».store.definition as StoreUint
  with evidenceDictionary [canWriteUint]
  | (k v : Word) => [storedAt uintTy k, uintValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignUint
  at [storageTy(uintTy), uintTy] with evidenceDictionary [canWriteUint]
  | (k v : Word) => [storedAt uintTy k, uintValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».load.definition as TypeLoadUint
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».load.definition as LoadUint

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem TypeLoadUint.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadUint.body p) [] [.word k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadUint [wrapped]

@[solcore_law] theorem LoadUint.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadUint.body p) [] [storedAt uintTy k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run LoadUint
end

/-! `address` -/

solcore_derive Sol.Std.std.«impl#StorageType<address>».store.definition as StoreTypeAddress
  | (k v : Word) => [.word k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanWrite<storage(address),address>».write.definition as WriteAddress
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanStore<storage(address),address>».store.definition as StoreAddress
  with evidenceDictionary [canWriteAddress]
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignAddress
  at [storageTy(addressTy), addressTy] with evidenceDictionary [canWriteAddress]
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_prepare Sol.Std.std.«impl#StorageType<address>».load.definition as TypeLoadAddress
solcore_prepare Sol.Std.std.«impl#CanStore<storage(address),address>».load.definition as LoadAddress

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `StorageType<address>.load(k)`: the address in slot `k`, or the revert of `address(w)`. -/
@[solcore_law] theorem TypeLoadAddress.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadAddress.body p) [] [.word k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run TypeLoadAddress [guardedResult, guardedState, AddressClean, clean]

@[solcore_law] theorem LoadAddress.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadAddress.body p) [] [storedAt addressTy k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run LoadAddress [guardedResult, guardedState, AddressClean, clean]
end

/-! `bool` -/

-- `CanWrite<storage<bool>, bool>.write(storage(k), b)` writes `frombool(b)`, 1 or 0, to slot `k`.
solcore_derive Sol.Std.std.«impl#CanWrite<storage(bool),bool>».write.definition as WriteBool
  | (k : Word) (b : Bool) => [storedAt boolTy k, .bool b] yields (.ok .unit) leaving (Evm.sstore k (flagWord b))

solcore_derive Sol.Std.std.«impl#CanStore<storage(bool),bool>».store.definition as StoreBool
  with evidenceDictionary [canWriteBool]
  | (k : Word) (b : Bool) => [storedAt boolTy k, .bool b] yields (.ok .unit) leaving (Evm.sstore k (flagWord b))

solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignBool
  at [storageTy(boolTy), boolTy] with evidenceDictionary [canWriteBool]
  | (k : Word) (b : Bool) => [storedAt boolTy k, .bool b] yields (.ok .unit) leaving (Evm.sstore k (flagWord b))

solcore_prepare Sol.Std.std.«impl#CanStore<storage(bool),bool>».load.definition as LoadBool

/-- `CanStore<storage<bool>, bool>.load(storage(k))` is `tobool` of slot `k`'s word: `false` for 0,
`true` for every other word, a dirty one included. -/
@[solcore_law] theorem LoadBool.law {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
    (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadBool.body p) [] [storedAt boolTy k]) h
      (.ok (.bool (decide (h.evm.storage k ≠ Word.zero)))) h.evm := by
  solcore_run LoadBool

/-! `StorageCopy<t>.copySlot(dst, src)` copies slot `src`'s word to slot `dst`. -/

solcore_derive Sol.Std.std.«impl#StorageCopy<word>».copySlot.definition as CopyWord
  | (d s : Word) => [storedAt .word d, storedAt .word s] yields (.ok .unit)
    leaving (fun σ => Evm.sstore d (σ.storage s) σ)

solcore_derive Sol.Std.std.«impl#StorageCopy<uint256>».copySlot.definition as CopyUint
  | (d s : Word) => [storedAt uintTy d, storedAt uintTy s] yields (.ok .unit)
    leaving (fun σ => Evm.sstore d (σ.storage s) σ)

solcore_derive Sol.Std.std.«impl#StorageCopy<address>».copySlot.definition as CopyAddress
  | (d s : Word) => [storedAt addressTy d, storedAt addressTy s] yields (.ok .unit)
    leaving (fun σ => Evm.sstore d (σ.storage s) σ)

/-! The laws' names before plan V, kept until V10. -/

@[deprecated StoreTypeUint.law (since := "2026-12-12")]
theorem storeTypeUint_law : type_of% @StoreTypeUint.law := @StoreTypeUint.law
@[deprecated WriteUint.law (since := "2026-12-12")]
theorem writeUint_law : type_of% @WriteUint.law := @WriteUint.law
@[deprecated StoreUint.law (since := "2026-12-12")]
theorem storeUint_law : type_of% @StoreUint.law := @StoreUint.law
@[deprecated AssignUint.law (since := "2026-12-12")]
theorem assignUint_law : type_of% @AssignUint.law := @AssignUint.law
@[deprecated TypeLoadUint.law (since := "2026-12-12")]
theorem typeLoadUint_law : type_of% @TypeLoadUint.law := @TypeLoadUint.law
@[deprecated LoadUint.law (since := "2026-12-12")]
theorem loadUint_law : type_of% @LoadUint.law := @LoadUint.law
@[deprecated TypeLoadAddress.law (since := "2026-12-12")]
theorem typeLoadAddress_law : type_of% @TypeLoadAddress.law := @TypeLoadAddress.law
@[deprecated LoadAddress.law (since := "2026-12-12")]
theorem loadAddress_law : type_of% @LoadAddress.law := @LoadAddress.law
@[deprecated WriteBool.law (since := "2026-12-12")]
theorem writeBool_law : type_of% @WriteBool.law := @WriteBool.law
@[deprecated StoreBool.law (since := "2026-12-12")]
theorem storeBool_law : type_of% @StoreBool.law := @StoreBool.law
@[deprecated AssignBool.law (since := "2026-12-12")]
theorem assignBool_law : type_of% @AssignBool.law := @AssignBool.law
@[deprecated LoadBool.law (since := "2026-12-12")]
theorem loadBool_law : type_of% @LoadBool.law := @LoadBool.law
@[deprecated CopyWord.law (since := "2026-12-12")]
theorem copyWord_law : type_of% @CopyWord.law := @CopyWord.law
@[deprecated CopyUint.law (since := "2026-12-12")]
theorem copyUint_law : type_of% @CopyUint.law := @CopyUint.law
@[deprecated CopyAddress.law (since := "2026-12-12")]
theorem copyAddress_law : type_of% @CopyAddress.law := @CopyAddress.law

end Solcore.Prove.StdLaws
