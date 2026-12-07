import Solcore.Prove.Std.Laws.Instances
import Solcore.Prove.Std.Laws.WordStorage

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "Stored(" t ")" => TypeSystem.Ty.nominal Sol.Std.std.storage.id [t]
local notation "canStoreUint" => discharge Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».signature [] []

solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».store.definition as StoreTypeUint
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».store.definition as StoreUint

solcore_prepare Sol.Std.std.«impl#CanStore<storage(address),address>».load.definition as LoadAddress
solcore_prepare Sol.Std.std.«impl#StorageType<address>».load.definition as TypeLoadAddress
solcore_prepare Sol.Std.std.«impl#CanStore<storage(uint256),uint256>».load.definition as LoadUint
solcore_prepare Sol.Std.std.«impl#StorageType<uint256>».load.definition as TypeLoadUint
solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignUint at [Stored(Uint), Uint]
  with evidenceDictionary [canStoreUint]

solcore_storage_rep at addressTy as RepStorageAddress
solcore_storage_rep at uintTy as RepStoredUint

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem storeTypeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreTypeUint.body p) [] [.word k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreTypeUint

@[solcore_law] theorem storeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreUint.body p) [] [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreUint

@[solcore_law] theorem typeLoadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadAddress.body p) [] [.word k]) h
      (.ok (addressValue (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadAddress [wrapped]

@[solcore_law] theorem loadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadAddress.body p) [] [storedAt addressTy k]) h
      (.ok (addressValue (h.evm.storage k))) h.evm := by
  solcore_run LoadAddress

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

omit ext

solcore_derive Sol.Std.std.«impl#StorageType<address>».store.definition as StoreTypeAddress
  | (k v : Word) => [.word k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#CanStore<storage(address),address>».store.definition as StoreAddress
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignAddress
  at [Stored(addressTy), addressTy]
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanStore<storage(address),address>».signature [] []]
  | (k v : Word) => [storedAt addressTy k, addressValue v] yields (.ok .unit) leaving (Evm.sstore k v)

end Solcore.Prove.StdLaws
