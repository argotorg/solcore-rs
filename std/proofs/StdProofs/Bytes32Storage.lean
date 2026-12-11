import StdProofs.Storage
import StdProofs.Events

/-! `bytes32` in storage, as `uint256`'s laws in `Storage`: its size, `StorageType`'s load and
store, the reference's load, write and store (with the caller's `CanWrite` evidence); and
`StorageCopy.copySlot` at `word`, `uint256`, `bytes32` and `address`, which copies one slot's word. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "B32" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id)
local notation "canWriteB32" =>
  discharge Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>».signature [] []

solcore_storage_rep at B32 as RepStorageBytes32
solcore_prepare Sol.Std.std.«impl#StorageSize<bytes32>».size.definition as SizeBytes32
solcore_prepare Sol.Std.std.«impl#StorageType<bytes32>».load.definition as TypeLoadBytes32
solcore_prepare Sol.Std.std.«impl#StorageType<bytes32>».store.definition as StoreTypeBytes32
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bytes32),bytes32>».load.definition as LoadBytes32
solcore_prepare Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>».write.definition as WriteBytes32
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bytes32),bytes32>».store.definition as StoreBytes32
  with evidenceDictionary [canWriteB32]
solcore_prepare Sol.Std.std.«impl#StorageCopy<word>».copySlot.definition as CopyWord
solcore_prepare Sol.Std.std.«impl#StorageCopy<uint256>».copySlot.definition as CopyUint
solcore_prepare Sol.Std.std.«impl#StorageCopy<bytes32>».copySlot.definition as CopyBytes32
solcore_prepare Sol.Std.std.«impl#StorageCopy<address>».copySlot.definition as CopyAddress

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sizeBytes32_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeBytes32.body p) [] [proxy]) h (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeBytes32

@[solcore_law] theorem typeLoadBytes32_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadBytes32.body p) [] [.word k]) h
      (.ok (RepBytes32.encode (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadBytes32 [RepBytes32.encode, wrapped]

@[solcore_law] theorem storeTypeBytes32_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreTypeBytes32.body p) [] [.word k, RepBytes32.encode v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreTypeBytes32

@[solcore_law] theorem loadBytes32_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadBytes32.body p) [] [storedAt B32 k]) h
      (.ok (RepBytes32.encode (h.evm.storage k))) h.evm := by
  solcore_run LoadBytes32

@[solcore_law] theorem writeBytes32_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (WriteBytes32.body p) [] [storedAt B32 k, RepBytes32.encode v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run WriteBytes32

@[solcore_law] theorem storeBytes32_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreBytes32.body p) StoreBytes32.evidence [storedAt B32 k, RepBytes32.encode v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreBytes32

/-- `StorageCopy<word>.copySlot(dst, src)` copies slot `src`'s word to slot `dst`. -/
@[solcore_law] theorem copyWord_law (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyWord.body p) [] [storedAt .word d, storedAt .word s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) := by
  solcore_run CopyWord

@[solcore_law] theorem copyUint_law (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyUint.body p) [] [storedAt uintTy d, storedAt uintTy s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) := by
  solcore_run CopyUint

@[solcore_law] theorem copyBytes32_law (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyBytes32.body p) [] [storedAt B32 d, storedAt B32 s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) := by
  solcore_run CopyBytes32

@[solcore_law] theorem copyAddress_law (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyAddress.body p) [] [storedAt addressTy d, storedAt addressTy s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) := by
  solcore_run CopyAddress
end
end Solcore.Prove.StdLaws
