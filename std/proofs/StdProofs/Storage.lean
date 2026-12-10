import StdProofs.Instances
import StdProofs.WordStorage
import StdProofs.Conversion

/-! `uint256`, `address` and `bool` in storage. A store and an assignment go through the write
capability `CanWrite`, so they run with the caller's evidence of `storage<t>: CanWrite<t>`. An
address load calls the checking `address(w)`: a slot whose word has a bit above the low 160
reverts with `DirtyHigherBitsForAddress()`. A `bool` load is `tobool` of the word, so it checks
nothing: every word other than 0 reads `true`. A `bool` write stores `frombool`'s 1 or 0. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "Stored(" t ")" => TypeSystem.Ty.nominal Sol.Std.std.storage.id [t]
local notation "canWriteUint" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>».signature [] []
local notation "canWriteAddress" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(address),address>».signature [] []

solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».store.definition as StoreTypeUint
solcore_prepare Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>».write.definition as WriteUint
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».store.definition as StoreUint
  with evidenceDictionary [canWriteUint]

solcore_prepare Sol.Std.std.«impl#CanStore<storage(address),address>».load.definition as LoadAddress
solcore_prepare Sol.Std.std.«impl#StorageType<address>».load.definition as TypeLoadAddress
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».load.definition as LoadUint
solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».load.definition as TypeLoadUint
solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignUint at [Stored(Uint), Uint]
  with evidenceDictionary [canWriteUint]

solcore_storage_rep at addressTy as RepStorageAddress
solcore_storage_rep at uintTy as RepStoredUint

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem storeTypeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreTypeUint.body p) [] [.word k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreTypeUint

/-- `CanWrite<storage<uint256>, uint256>.write(storage(k), v)` writes `v` to slot `k`. -/
@[solcore_law] theorem writeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (WriteUint.body p) [] [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run WriteUint

@[solcore_law] theorem storeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreUint.body p) StoreUint.evidence [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreUint

/-- `StorageType<address>.load(k)`: the address in slot `k`, or the revert of `address(w)`. -/
@[solcore_law] theorem typeLoadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadAddress.body p) [] [.word k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run TypeLoadAddress [guardedResult, guardedState, AddressClean, clean]

@[solcore_law] theorem loadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadAddress.body p) [] [storedAt addressTy k]) h
      (guardedResult (decide (AddressClean (h.evm.storage k))) (addressValue (h.evm.storage k)) dirtyAddress)
      (guardedState (decide (AddressClean (h.evm.storage k))) dirtyAddress h.evm) := by
  by_cases clean : AddressClean (h.evm.storage k) <;>
    solcore_run LoadAddress [guardedResult, guardedState, AddressClean, clean]

@[solcore_law] theorem typeLoadUint_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadUint.body p) [] [.word k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadUint [wrapped]

@[solcore_law] theorem loadUint_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadUint.body p) [] [storedAt uintTy k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run LoadUint

@[solcore_law] theorem assignUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (AssignUint.body p) AssignUint.evidence [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run AssignUint
end

solcore_derive Sol.Std.std.«impl#StorageType<address>».store.definition as StoreTypeAddress
  | (k v : Word) => [.word k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanWrite<storage(address),address>».write.definition as WriteAddress
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanStore<storage(address),address>».store.definition as StoreAddress
  with evidenceDictionary [canWriteAddress]
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignAddress
  at [Stored(addressTy), addressTy]
  with evidenceDictionary [canWriteAddress]
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

local notation "boolTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
local notation "canWriteBool" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(bool),bool>».signature [] []

solcore_storage_rep at boolTy as RepStorageBool
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bool),bool>».load.definition as LoadBool
solcore_prepare Sol.Std.std.«impl#CanWrite<storage(bool),bool>».write.definition as WriteBool
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bool),bool>».store.definition as StoreBool
  with evidenceDictionary [canWriteBool]
solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignBool at [Stored(boolTy), boolTy]
  with evidenceDictionary [canWriteBool]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `CanStore<storage<bool>, bool>.load(storage(k))` is `tobool` of slot `k`'s word: `false` for 0,
`true` for every other word, a dirty one included. -/
@[solcore_law] theorem loadBool_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadBool.body p) [] [storedAt boolTy k]) h
      (.ok (.bool (decide (h.evm.storage k ≠ Word.zero)))) h.evm := by
  solcore_run LoadBool

/-- `CanWrite<storage<bool>, bool>.write(storage(k), b)` writes `frombool(b)`, 1 or 0, to slot `k`. -/
@[solcore_law] theorem writeBool_law (k : Word) (b : Bool) (h : Heap) :
    CallOutcome (invokeBody p (WriteBool.body p) [] [storedAt boolTy k, .bool b]) h
      (.ok .unit) (Evm.sstore k (flagWord b) h.evm) := by
  solcore_run WriteBool

@[solcore_law] theorem storeBool_law (k : Word) (b : Bool) (h : Heap) :
    CallOutcome (invokeBody p (StoreBool.body p) StoreBool.evidence [storedAt boolTy k, .bool b]) h
      (.ok .unit) (Evm.sstore k (flagWord b) h.evm) := by
  solcore_run StoreBool

@[solcore_law] theorem assignBool_law (k : Word) (b : Bool) (h : Heap) :
    CallOutcome (invokeBody p (AssignBool.body p) AssignBool.evidence [storedAt boolTy k, .bool b]) h
      (.ok .unit) (Evm.sstore k (flagWord b) h.evm) := by
  solcore_run AssignBool
end

end Solcore.Prove.StdLaws
