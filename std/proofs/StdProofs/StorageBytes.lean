import StdProofs.StorageArrays
import StdProofs.UnitDispatch
import StdProofs.MessageReverts
import StdProofs.Events

/-! Storage `bytes` and `string` in Solidity's short (in-place) encoding, and `memref` at `uint256`
and `bytes32`.

A short value (fewer than 32 bytes) sits in its slot: its bytes from the top, and twice its
length in the low byte. `storeBytesFromMemory` and `loadBytesFromStorage` have laws for that
case: the store when the length memory holds is at most 31, the load when the slot's low bit is
clear. Their long case (the data from the keccak of the slot) runs a loop and has no law here.
The `CanStore`/`CanWrite` impls at `storage(string)`, `storage(bytes)` and StorageGeneric's
`storage(memory(string))`, `storage(memory(bytes))` call them, so their laws carry the same
premises, and so do `push` and `RValueIdxAccess` at an array of `string` or `bytes` and `readStorage` at
`memory(string)` and `memory(bytes)`. `memref` at `uint256` and `bytes32` reads and writes the word at its address. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI

local notation "stringTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)
local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memStringTy" =>
  TypeSystem.Ty.application (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)) stringTy
local notation "memBytesTy" =>
  TypeSystem.Ty.application (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)) bytesTy
local notation "memString" => storageRef Sol.Std.std.memory.id stringTy
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy

/-- The length a slot holding `v` gives a short `bytes` or `string`: half its low byte. -/
def shortLength (v : Word) : Word := (v.udiv (Word.ofNatModulo 2)).bitAnd (Word.ofNatModulo 127)

/-- Where `loadBytesFromStorage` ends the short value of a slot holding `v` it copies to `ptr`:
after the length word, and after one data word unless the value is empty. -/
def shortEnd (ptr v : Word) : Word :=
  (ptr.add (Word.ofNatModulo 32)).add (if shortLength v = Word.zero then Word.zero else Word.ofNatModulo 32)

/-- The state after `loadBytesFromStorage` copies the short value of a slot holding `v` to
`ptr`: its length at `ptr`, then the slot's data bytes (the slot without its low byte). -/
def shortLoaded (ptr v : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt s ptr.val (shortLength v)) (ptr.add (Word.ofNatModulo 32)).val
    (v.bitAnd (Word.ofNatModulo 255).bitNot)

/-- The state after `CanStore.load` at a `storage(string)` or `storage(bytes)` slot `k` holding a
short value: the value copied to the free pointer, and the free pointer moved past it. -/
def shortLoadState (k : Word) (s : Evm.State) : Evm.State :=
  storeAt (shortLoaded (freePtr s) (s.storage k) (grow s 96)) 64 (shortEnd (freePtr s) (s.storage k))

/-- The word `storeBytesFromMemory` writes to a slot for a short value of length `n` (at most 31)
whose data word is `d`: the data's first `n` bytes, and `2·n` in the low byte. -/
def shortSlot (n d : Word) : Word :=
  (d.bitAnd (Word.maximum.shiftRight ((Word.ofNatModulo 8).mul n)).bitNot).bitOr ((Word.ofNatModulo 2).mul n)

/-- The state after `storeBytesFromMemory` stores at slot `k` the short value memory holds at
`src` (its length word, then its data): a zero slot for the empty value, else `shortSlot`; memory
active up to the words read. -/
def shortStored (k src : Word) (s : Evm.State) : Evm.State :=
  if Evm.readWord s.memory src.val = Word.zero then Evm.sstore k Word.zero (grow s (src.val + 32))
  else Evm.sstore k (shortSlot (Evm.readWord s.memory src.val) (Evm.readWord s.memory (src.val + 32)))
    (grow (grow s (src.val + 32)) (src.val + 64))

private theorem iszero_flag (v : Word) (s : Evm.State) :
    Evm.iszero v s = flagWord (decide (v = Word.zero)) := by
  change flagWord (v == Word.zero) = _
  rw [Bool.beq_eq_decide_eq]

private theorem grow_storage (s : Evm.State) (n : Nat) : (grow s n).storage = s.storage := rfl

private theorem add32_val (ptr : Word) (fits : ptr.val + 64 ≤ wordModulus) :
    (ptr.add (Word.ofNatModulo 32)).val = ptr.val + 32 := by
  simp only [Word.add, Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (a := 32) (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

/-- After `shortLoadState`, memory holds the value's length at the old free pointer. -/
theorem shortLoadState_length (k : Word) (s : Evm.State) (above : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 64 ≤ wordModulus) :
    Evm.readWord (shortLoadState k s).memory (freePtr s).val = shortLength (s.storage k) := by
  simp only [shortLoadState, shortLoaded, storeAt, grow]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr (by omega)),
    Evm.readWord_writeWord_disjoint _ _ _ _ (.inl (by rw [add32_val _ fits]; omega)), Evm.readWord_writeWord]

private theorem memory_clearFrom (start : Word) :
    ∀ (n : Nat) (i : Word) (s : Evm.State), (clearFrom start n i s).memory = s.memory
  | 0, _, _ => rfl
  | n + 1, i, s => by simp only [clearFrom]; rw [memory_clearFrom start n]; rfl

private theorem memory_resizeState (k n : Word) (s : Evm.State) :
    (resizeState k n s).memory = (hashWordMemory k s).memory := by
  simp only [resizeState, Evm.sstore]
  split <;> simp only [memory_clearFrom]

/-- `push` at an element of `string` or `bytes` leaves memory from 32 on as it was. -/
private theorem readWord_pushed (k n : Word) (s : Evm.State) (o : Nat) (above : 32 ≤ o) :
    Evm.readWord (hashWordMemory k (resizeState k n s)).memory o = Evm.readWord s.memory o := by
  simp only [hashWordMemory]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr (by omega)), memory_resizeState]
  simp only [hashWordMemory]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr (by omega))]

/-- The state after `push` stores the short value memory holds at `src` as a new last element of
the array at `k`: the length grows by one, then the element's slot gets the value. -/
def pushStoredState (k src : Word) (s : Evm.State) : Evm.State :=
  let n := s.storage k
  shortStored ((arrayData k).add n) src (hashWordMemory k (resizeState k (n.add (Word.ofNatModulo 1)) s))

solcore_prepare Sol.Std.std.borWord.definition as BytesBorWord
solcore_prepare Sol.Std.std.«impl#BitOr<word>».bor.definition as BytesBor
solcore_prepare Sol.Std.std.loadBytesFromStorage.definition as LoadBytes
solcore_prepare Sol.Std.std.storeBytesFromMemory.definition as StoreBytes

solcore_storage_rep at stringTy as RepStoredString
solcore_storage_rep at bytesTy as RepStoredBytes
solcore_storage_rep at memStringTy as RepStoredMemoryString
solcore_storage_rep at memBytesTy as RepStoredMemoryBytes

solcore_prepare Sol.Std.std.«impl#CanWrite<storage(string),memory(string)>».write.definition as StoredString.Write
solcore_prepare Sol.Std.std.«impl#CanStore<storage(string),memory(string)>».store.definition as StoredString.Store
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(string),memory(string)>».signature [] []]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(string),memory(string)>».load.definition as StoredString.Load
solcore_prepare Sol.Std.std.«impl#StorageCopy<string>».copySlot.definition as StoredString.Copy
solcore_prepare Sol.Std.std.«impl#CanWrite<storage(bytes),memory(bytes)>».write.definition as StoredBytes.Write
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bytes),memory(bytes)>».store.definition as StoredBytes.Store
  with evidenceDictionary [discharge Sol.Std.std.«impl#CanWrite<storage(bytes),memory(bytes)>».signature [] []]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(bytes),memory(bytes)>».load.definition as StoredBytes.Load
solcore_prepare Sol.Std.std.«impl#StorageCopy<bytes>».copySlot.definition as StoredBytes.Copy

solcore_prepare Sol.Std.StorageGeneric.«impl#CanWrite<storage(memory(string)),memory(string)>».write.definition
  as StoredMemoryString.Write
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(string)),memory(string)>».store.definition
  as StoredMemoryString.Store with evidenceDictionary
  [discharge Sol.Std.StorageGeneric.«impl#CanWrite<storage(memory(string)),memory(string)>».signature [] []]
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(string)),memory(string)>».load.definition
  as StoredMemoryString.Load
solcore_prepare Sol.Std.StorageGeneric.«impl#CanWrite<storage(memory(bytes)),memory(bytes)>».write.definition
  as StoredMemoryBytes.Write
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(bytes)),memory(bytes)>».store.definition
  as StoredMemoryBytes.Store with evidenceDictionary
  [discharge Sol.Std.StorageGeneric.«impl#CanWrite<storage(memory(bytes)),memory(bytes)>».signature [] []]
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(bytes)),memory(bytes)>».load.definition
  as StoredMemoryBytes.Load

solcore_prepare Sol.Std.std.«impl#CanWrite<memref($0),$0>».write.definition as MemrefUint.Write at [uintTy]
  with evidenceDictionary [RepUint.member]
solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».load.definition as MemrefUint.Load at [uintTy]
  with evidenceDictionary [RepUint.member]
solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».store.definition as MemrefUint.Store at [uintTy]
  with evidenceDictionary [RepUint.member,
    discharge Sol.Std.std.«impl#CanWrite<memref($0),$0>».signature [uintTy] [RepUint.member]]
solcore_prepare Sol.Std.std.«impl#CanWrite<memref($0),$0>».write.definition as MemrefBytes32.Write at [(TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id))]
  with evidenceDictionary [RepBytes32.member]
solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».load.definition as MemrefBytes32.Load at [(TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id))]
  with evidenceDictionary [RepBytes32.member]
solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».store.definition as MemrefBytes32.Store at [(TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id))]
  with evidenceDictionary [RepBytes32.member,
    discharge Sol.Std.std.«impl#CanWrite<memref($0),$0>».signature [(TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id))] [RepBytes32.member]]

solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayString.Rvalue
  at [stringTy, memStringTy, uintTy] with evidenceDictionary
  [discharge Sol.Std.std.«impl#CanStore<storage(string),memory(string)>».signature [] [], RepUint.member, SizeString.layout.member]
solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition as ArrayBytes.Rvalue
  at [bytesTy, memBytesTy, uintTy] with evidenceDictionary
  [discharge Sol.Std.std.«impl#CanStore<storage(bytes),memory(bytes)>».signature [] [], RepUint.member, SizeBytes.layout.member]
solcore_prepare Sol.Std.std.readStorage.definition as MemoryString.Read at [memStringTy] with evidenceDictionary
  [discharge Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(string)),memory(string)>».signature [] []]
solcore_prepare Sol.Std.std.readStorage.definition as MemoryBytes.Read at [memBytesTy] with evidenceDictionary
  [discharge Sol.Std.StorageGeneric.«impl#CanStore<storage(memory(bytes)),memory(bytes)>».signature [] []]

solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayString.Push
  at [stringTy, memStringTy] with evidenceDictionary
  [discharge Sol.Std.std.«impl#CanWrite<storage(string),memory(string)>».signature [] [], SizeString.layout.member]
solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition as ArrayBytes.Push
  at [bytesTy, memBytesTy] with evidenceDictionary
  [discharge Sol.Std.std.«impl#CanWrite<storage(bytes),memory(bytes)>».signature [] [], SizeBytes.layout.member]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-! `borWord` and `BitOr<word>.bor` are lane Q's bodies: their laws here are not registered. -/

theorem bytesBorWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p BytesBorWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.or a b h.evm))) h.evm := by
  have := OpcodeLaw.bitOr ext
  solcore_run BytesBorWord

theorem bytesBor_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (BytesBor.body p) [] [.word a, .word b]) h (.ok (.word (Evm.or a b h.evm))) h.evm := by
  have := bytesBorWord_law ext
  solcore_run BytesBor

/-- `loadBytesFromStorage` copies the short value of slot `k` to `ptr` and returns its end. -/
@[solcore_law] theorem loadBytes_short (k ptr : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : ptr.val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p LoadBytes.instantiation [] [.word k, .word ptr]) h
      (.ok (.word (shortEnd ptr (h.evm.storage k)))) (shortLoaded ptr (h.evm.storage k) h.evm) := by
  have := arrayWordDiv_law ext
  have := arrayWordMul_law ext
  have st (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mstore_law ext o v h fits
  have f1 : ptr.val + 32 ≤ wordModulus := by omega
  have f2 : (ptr.add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by rw [add32_val ptr fits]; omega
  by_cases z : ((h.evm.storage k).udiv (Word.ofNatModulo 2)).bitAnd (Word.ofNatModulo 127) = Word.zero <;>
  solcore_run LoadBytes [short, Tactic.write_append, List.set, shortEnd, shortLoaded, shortLength, iszero_flag,
    flagWord, z, one_ne_zero_word, show (Word.ofNatModulo 1).mul (Word.ofNatModulo 32) = Word.ofNatModulo 32 by decide,
    show Word.zero.mul (Word.ofNatModulo 32) = Word.zero by decide]

/-- `storeBytesFromMemory` stores at slot `k` the short value memory holds at `src`. -/
@[solcore_law] theorem storeBytes_short (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p StoreBytes.instantiation [] [.word k, .word src]) h
      (.ok .unit) (shortStored k src h.evm) := by
  have := arrayWordDiv_law ext
  have := arrayWordMul_law ext
  have := bytesBor_law ext
  have ld (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mload_law ext o h fits
  have f1 : src.val + 32 ≤ wordModulus := by omega
  have f2 : (src.add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by rw [add32_val src fits]; omega
  by_cases empty : Evm.readWord h.evm.memory src.val = Word.zero <;>
  solcore_run StoreBytes [short, empty, Tactic.write_append, List.set, Fin.not_lt.mp short,
    show ¬ (Word.ofNatModulo 31 < Word.zero) by decide, show Word.zero ≤ Word.ofNatModulo 31 by decide,
    shortStored, shortSlot, Evm.or, add32_val src fits, grow, show Word.zero.bitOr Word.zero = Word.zero by decide]

@[solcore_law] theorem StoredString.Write.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredString.Write.body p) StoredString.Write.evidence
      [storedAt stringTy k, memString src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredString.Write

@[solcore_law] theorem StoredString.Store.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredString.Store.body p) StoredString.Store.evidence
      [storedAt stringTy k, memString src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredString.Store

@[solcore_law] theorem StoredString.Load.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredString.Load.body p) StoredString.Load.evidence [storedAt stringTy k]) h
      (.ok (memString (freePtr h.evm)))
      (shortLoadState k h.evm) := by
  have load (cells : List Cell) := loadBytes_short ext k (freePtr h.evm) ⟨cells, grow h.evm 96⟩ short fits
  solcore_run StoredString.Load [shortLoadState, grow_storage]

/-- `StorageCopy.copySlot` copies a short value through memory: a load to the free pointer, then a
store of what it loaded. -/
@[solcore_law] theorem StoredString.Copy.law (dst src : Word) (h : Heap)
    (short : (h.evm.storage src).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (below : ¬ (Word.ofNatModulo 31 < shortLength (h.evm.storage src)))
    (above : 96 ≤ (freePtr h.evm).val) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredString.Copy.body p) StoredString.Copy.evidence [storedAt stringTy dst, storedAt stringTy src]) h
      (.ok .unit) (shortStored dst (freePtr h.evm) (shortLoadState src h.evm)) := by
  have store (cells : List Cell) := StoredString.Store.law ext dst (freePtr h.evm) ⟨cells, shortLoadState src h.evm⟩
    (by simp only [shortLoadState_length src h.evm above fits]; exact below) fits
  solcore_run StoredString.Copy

@[solcore_law] theorem StoredBytes.Write.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredBytes.Write.body p) StoredBytes.Write.evidence
      [storedAt bytesTy k, memBytes src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredBytes.Write

@[solcore_law] theorem StoredBytes.Store.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredBytes.Store.body p) StoredBytes.Store.evidence
      [storedAt bytesTy k, memBytes src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredBytes.Store

@[solcore_law] theorem StoredBytes.Load.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredBytes.Load.body p) StoredBytes.Load.evidence [storedAt bytesTy k]) h
      (.ok (memBytes (freePtr h.evm)))
      (shortLoadState k h.evm) := by
  have load (cells : List Cell) := loadBytes_short ext k (freePtr h.evm) ⟨cells, grow h.evm 96⟩ short fits
  solcore_run StoredBytes.Load [shortLoadState, grow_storage]

/-- `StorageCopy.copySlot` copies a short value through memory: a load to the free pointer, then a
store of what it loaded. -/
@[solcore_law] theorem StoredBytes.Copy.law (dst src : Word) (h : Heap)
    (short : (h.evm.storage src).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (below : ¬ (Word.ofNatModulo 31 < shortLength (h.evm.storage src)))
    (above : 96 ≤ (freePtr h.evm).val) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredBytes.Copy.body p) StoredBytes.Copy.evidence [storedAt bytesTy dst, storedAt bytesTy src]) h
      (.ok .unit) (shortStored dst (freePtr h.evm) (shortLoadState src h.evm)) := by
  have store (cells : List Cell) := StoredBytes.Store.law ext dst (freePtr h.evm) ⟨cells, shortLoadState src h.evm⟩
    (by simp only [shortLoadState_length src h.evm above fits]; exact below) fits
  solcore_run StoredBytes.Copy

@[solcore_law] theorem StoredMemoryString.Write.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryString.Write.body p) StoredMemoryString.Write.evidence
      [storedAt memStringTy k, memString src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredMemoryString.Write [storage_constructed stringTy]

@[solcore_law] theorem StoredMemoryString.Store.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryString.Store.body p) StoredMemoryString.Store.evidence
      [storedAt memStringTy k, memString src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredMemoryString.Store

@[solcore_law] theorem StoredMemoryString.Load.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryString.Load.body p) StoredMemoryString.Load.evidence
      [storedAt memStringTy k]) h
      (.ok (memString (freePtr h.evm)))
      (shortLoadState k h.evm) := by
  solcore_run StoredMemoryString.Load [storage_constructed stringTy]

@[solcore_law] theorem StoredMemoryBytes.Write.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryBytes.Write.body p) StoredMemoryBytes.Write.evidence
      [storedAt memBytesTy k, memBytes src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredMemoryBytes.Write [storage_constructed bytesTy]

@[solcore_law] theorem StoredMemoryBytes.Store.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryBytes.Store.body p) StoredMemoryBytes.Store.evidence
      [storedAt memBytesTy k, memBytes src]) h (.ok .unit) (shortStored k src h.evm) := by
  solcore_run StoredMemoryBytes.Store

@[solcore_law] theorem StoredMemoryBytes.Load.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (invokeBody p (StoredMemoryBytes.Load.body p) StoredMemoryBytes.Load.evidence
      [storedAt memBytesTy k]) h
      (.ok (memBytes (freePtr h.evm)))
      (shortLoadState k h.evm) := by
  solcore_run StoredMemoryBytes.Load [storage_constructed bytesTy]

/-- `CanWrite<memref>.write` is lane M's body: its law here is not registered. -/
theorem MemrefUint.Write.law (a v : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefUint.Write.body p) MemrefUint.Write.evidence
      [storageRef Sol.Std.std.memref.id uintTy a, uintValue v]) h (.ok .unit) (storeAt h.evm a.val v) := by
  have st (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mstore_law ext o v h fits
  solcore_run MemrefUint.Write [storageRef, fits]

@[solcore_law] theorem MemrefUint.Load.law (a : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefUint.Load.body p) MemrefUint.Load.evidence
      [storageRef Sol.Std.std.memref.id uintTy a]) h
      (.ok (uintValue (Evm.readWord h.evm.memory a.val))) (grow h.evm (a.val + 32)) := by
  have ld (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mload_law ext o h fits
  solcore_run MemrefUint.Load [storageRef, fits]

@[solcore_law] theorem MemrefUint.Store.law (a v : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefUint.Store.body p) MemrefUint.Store.evidence
      [storageRef Sol.Std.std.memref.id uintTy a, uintValue v]) h (.ok .unit) (storeAt h.evm a.val v) := by
  have w (h : Heap) := MemrefUint.Write.law ext a v h fits
  solcore_run MemrefUint.Store

/-- `CanWrite<memref>.write` is lane M's body: its law here is not registered. -/
theorem MemrefBytes32.Write.law (a v : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefBytes32.Write.body p) MemrefBytes32.Write.evidence
      [storageRef Sol.Std.std.memref.id (TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)) a, RepBytes32.encode v]) h (.ok .unit) (storeAt h.evm a.val v) := by
  have st (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mstore_law ext o v h fits
  solcore_run MemrefBytes32.Write [storageRef, fits]

@[solcore_law] theorem MemrefBytes32.Load.law (a : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefBytes32.Load.body p) MemrefBytes32.Load.evidence
      [storageRef Sol.Std.std.memref.id (TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)) a]) h
      (.ok (RepBytes32.encode (Evm.readWord h.evm.memory a.val)))
      (grow h.evm (a.val + 32)) := by
  have ld (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mload_law ext o h fits
  solcore_run MemrefBytes32.Load [storageRef, fits]

@[solcore_law] theorem MemrefBytes32.Store.law (a v : Word) (h : Heap) (fits : a.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemrefBytes32.Store.body p) MemrefBytes32.Store.evidence
      [storageRef Sol.Std.std.memref.id (TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)) a, RepBytes32.encode v]) h (.ok .unit) (storeAt h.evm a.val v) := by
  have w (h : Heap) := MemrefBytes32.Write.law ext a v h fits
  solcore_run MemrefBytes32.Store

/-- `arr[i]` read at a `string` element and a `uint256` index: `Panic(0x32)` unless `i` is below the
length, else the element's short value loaded to the free pointer. -/
@[solcore_law] theorem ArrayString.Rvalue.law (k i : Word) (h : Heap)
    (short : (h.evm.storage ((arrayData k).add i)).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    let ok := decide (i < h.evm.storage k)
    CallOutcome (invokeBody p (ArrayString.Rvalue.body p) ArrayString.Rvalue.evidence
        [.product (storedAt (arrayType stringTy) k) (uintValue i)]) h
      (panicUnless ok (Word.ofNatModulo 0x32) (memString (freePtr h.evm)))
      (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (shortLoadState ((arrayData k).add i) (hashWordMemory k h.evm))) := by
  dsimp only
  have load (cells : List Cell) := StoredString.Load.law ext ((arrayData k).add i) ⟨cells, hashWordMemory k h.evm⟩ short
    (by simp only [freePtr_hashWordMemory]; exact fits)
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    solcore_run ArrayString.Rvalue [panicUnless, panicStateUnless, inside, ge, freePtr_hashWordMemory]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayString.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage` at `memory(string)`, StorageGeneric's handle: the short value loaded to the free pointer. -/
@[solcore_law] theorem MemoryString.Read.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p MemoryString.Read.instantiation MemoryString.Read.evidence [storedAt memStringTy k]) h
      (.ok (memString (freePtr h.evm))) (shortLoadState k h.evm) := by
  solcore_run MemoryString.Read

/-- `arr[i]` read at a `bytes` element and a `uint256` index: `Panic(0x32)` unless `i` is below the
length, else the element's short value loaded to the free pointer. -/
@[solcore_law] theorem ArrayBytes.Rvalue.law (k i : Word) (h : Heap)
    (short : (h.evm.storage ((arrayData k).add i)).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    let ok := decide (i < h.evm.storage k)
    CallOutcome (invokeBody p (ArrayBytes.Rvalue.body p) ArrayBytes.Rvalue.evidence
        [.product (storedAt (arrayType bytesTy) k) (uintValue i)]) h
      (panicUnless ok (Word.ofNatModulo 0x32) (memBytes (freePtr h.evm)))
      (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (shortLoadState ((arrayData k).add i) (hashWordMemory k h.evm))) := by
  dsimp only
  have load (cells : List Cell) := StoredBytes.Load.law ext ((arrayData k).add i) ⟨cells, hashWordMemory k h.evm⟩ short
    (by simp only [freePtr_hashWordMemory]; exact fits)
  by_cases inside : i < h.evm.storage k
  · have ge : ¬ (h.evm.storage k ≤ i) := Fin.not_le.mpr inside
    solcore_run ArrayBytes.Rvalue [panicUnless, panicStateUnless, inside, ge, freePtr_hashWordMemory]
  · have ge : h.evm.storage k ≤ i := Fin.not_lt.mp inside
    have := arrayOutOfBounds_law ext
    solcore_run ArrayBytes.Rvalue [panicUnless, panicStateUnless, inside, ge]

/-- `readStorage` at `memory(bytes)`, StorageGeneric's handle: the short value loaded to the free pointer. -/
@[solcore_law] theorem MemoryBytes.Read.law (k : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p MemoryBytes.Read.instantiation MemoryBytes.Read.evidence [storedAt memBytesTy k]) h
      (.ok (memBytes (freePtr h.evm))) (shortLoadState k h.evm) := by
  solcore_run MemoryBytes.Read

/-- `push` at a `string` element: `Panic(0x41)` at the largest length, else the length grows and the
short value memory holds at `src` goes to the new last element. -/
@[solcore_law] theorem ArrayString.Push.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (above : 32 ≤ src.val) (fits : src.val + 64 ≤ wordModulus) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayString.Push.body p) ArrayString.Push.evidence
        [storedAt (arrayType stringTy) k, memString src]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushStoredState k src h.evm)) := by
  dsimp only
  have write (cells : List Cell) := StoredString.Write.law ext ((arrayData k).add (h.evm.storage k)) src
    ⟨cells, hashWordMemory k (resizeState k ((h.evm.storage k).add (Word.ofNatModulo 1)) h.evm)⟩
    (by simpa only [readWord_pushed _ _ _ _ above] using short) fits
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayString.Push [panicUnless, panicStateUnless, pushStoredState, full, uint_constructed]

/-- `push` at a `bytes` element: `Panic(0x41)` at the largest length, else the length grows and the
short value memory holds at `src` goes to the new last element. -/
@[solcore_law] theorem ArrayBytes.Push.law (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (above : 32 ≤ src.val) (fits : src.val + 64 ≤ wordModulus) :
    let ok := decide (h.evm.storage k ≠ Word.maximum)
    CallOutcome (invokeBody p (ArrayBytes.Push.body p) ArrayBytes.Push.evidence
        [storedAt (arrayType bytesTy) k, memBytes src]) h
      (panicUnless ok (Word.ofNatModulo 0x41) .unit)
      (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushStoredState k src h.evm)) := by
  dsimp only
  have write (cells : List Cell) := StoredBytes.Write.law ext ((arrayData k).add (h.evm.storage k)) src
    ⟨cells, hashWordMemory k (resizeState k ((h.evm.storage k).add (Word.ofNatModulo 1)) h.evm)⟩
    (by simpa only [readWord_pushed _ _ _ _ above] using short) fits
  by_cases full : h.evm.storage k = Word.maximum <;>
    solcore_run ArrayBytes.Push [panicUnless, panicStateUnless, pushStoredState, full, uint_constructed]
end
end Solcore.Prove.StdLaws
