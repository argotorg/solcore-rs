import StdProofs.StorageArrays
import StdProofs.UnitDispatch
import StdProofs.MessageReverts
import StdProofs.Events
import StdProofs.MemoryArrays
import StdProofs.Base.Words
import StdProofs.Base.Grow

/-! Storage `bytes` and `string` in Solidity's short (in-place) encoding.

A short value (fewer than 32 bytes) sits in its slot: its bytes from the top, and twice its
length in the low byte. `storeBytesFromMemory` and `loadBytesFromStorage` have laws for that
case: the store when the length memory holds is at most 31, the load when the slot's low bit is
clear. Their long case (the data from the keccak of the slot) runs a loop and has no law here.

`solcore_storage_short_bytes "t" at T as X` proves, at `string` and at `bytes`, the laws of the
bodies that call them, which carry the same premises: the `CanWrite`/`CanStore` impls and
`StorageCopy` at `storage(t)` and StorageGeneric's at `storage(memory(t))`, `readStorage` at
`memory(t)`, and `push` and `RValueIdxAccess` at an array of `t`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI
open StdTypes
open Project.Entry (field)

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

private theorem add32_val (ptr : Word) (fits : ptr.val + 64 ≤ wordModulus) :
    (ptr.add (Word.ofNatModulo 32)).val = ptr.val + 32 :=
  cursor_add_val ptr (Word.ofNatModulo 32) (by change ptr.val + 32 < wordModulus; omega)

-- The constants `loadBytesFromStorage` and `storeBytesFromMemory` compare and combine.
private theorem one_mul_32 : (Word.ofNatModulo 1).mul (Word.ofNatModulo 32) = Word.ofNatModulo 32 := by decide
private theorem not_31_lt_zero : ¬ (Word.ofNatModulo 31 < Word.zero) := by decide
private theorem zero_le_31 : Word.zero ≤ Word.ofNatModulo 31 := by decide
private theorem zero_bitOr_zero : Word.zero.bitOr Word.zero = Word.zero := by decide

/-- After `shortLoadState`, memory holds the value's length at the old free pointer. -/
theorem shortLoadState_length (k : Word) (s : Evm.State) (above : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 64 ≤ wordModulus) :
    Evm.readWord (shortLoadState k s).memory (freePtr s).val = shortLength (s.storage k) := by
  simp only [shortLoadState, shortLoaded, storeAt, grow]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr (by omega)),
    Evm.readWord_writeWord_disjoint _ _ _ _ (.inl (by rw [add32_val _ fits]; omega)), Evm.readWord_writeWord]

theorem memory_clearFrom (start : Word) :
    ∀ (n : Nat) (i : Word) (s : Evm.State), (clearFrom start n i s).memory = s.memory
  | 0, _, _ => rfl
  | n + 1, i, s => by simp only [clearFrom]; rw [memory_clearFrom start n]; rfl

theorem memory_resizeState (k n : Word) (s : Evm.State) :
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

solcore_prepare Sol.Std.std.loadBytesFromStorage.definition as LoadBytes
solcore_prepare Sol.Std.std.storeBytesFromMemory.definition as StoreBytes

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `loadBytesFromStorage` copies the short value of slot `k` to `ptr` and returns its end. -/
@[solcore_law] theorem loadBytes_short (k ptr : Word) (h : Heap)
    (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
    (fits : ptr.val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p LoadBytes.instantiation [] [.word k, .word ptr]) h
      (.ok (.word (shortEnd ptr (h.evm.storage k)))) (shortLoaded ptr (h.evm.storage k) h.evm) := by
  have st (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mstore_law ext o v h fits
  have f1 : ptr.val + 32 ≤ wordModulus := by omega
  have f2 : (ptr.add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by rw [add32_val ptr fits]; omega
  by_cases z : ((h.evm.storage k).udiv (Word.ofNatModulo 2)).bitAnd (Word.ofNatModulo 127) = Word.zero <;>
  solcore_run LoadBytes [short, Tactic.write_append, List.set, shortEnd, shortLoaded, shortLength,
    iszero_eq_flagWord, flagWord, z, one_ne_zero_word, one_mul_32, word_zero_mul]

/-- `storeBytesFromMemory` stores at slot `k` the short value memory holds at `src`. -/
@[solcore_law] theorem storeBytes_short (k src : Word) (h : Heap)
    (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
    (fits : src.val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p StoreBytes.instantiation [] [.word k, .word src]) h
      (.ok .unit) (shortStored k src h.evm) := by
  have ld (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) := mload_law ext o h fits
  have f1 : src.val + 32 ≤ wordModulus := by omega
  have f2 : (src.add (Word.ofNatModulo 32)).val + 32 ≤ wordModulus := by rw [add32_val src fits]; omega
  by_cases empty : Evm.readWord h.evm.memory src.val = Word.zero <;>
  solcore_run StoreBytes [short, empty, Tactic.write_append, List.set, Fin.not_lt.mp short,
    not_31_lt_zero, zero_le_31, shortStored, shortSlot, Evm.or, add32_val src fits, grow, zero_bitOr_zero]
end

/-- At std's `string` or `bytes` (`"t"`, the type `T`), the laws of a short value's storage, under
the premises of `storeBytes_short` (a write) and `loadBytes_short` (a read):
- `StoredX.Write`, `.Store`, `.Load`, `.Copy`: `storage(t)`'s `CanWrite.write`, `CanStore.store`,
  `CanStore.load` and `StorageCopy.copySlot`, a load to the free pointer then a store of it;
- `StoredMemoryX.Write`, `.Store`, `.Load`: StorageGeneric's at `storage(memory(t))`;
- `MemoryX.Read`: `readStorage` at `memory(t)`;
- `ArrayX.Rvalue` and `ArrayX.Push`: `RValueIdxAccess` at a `uint256` index and `push` at the array
  of `t` that `solcore_storage_array` named `ArrayX`. -/
syntax "solcore_storage_short_bytes " str " at " term " as " ident : command

elab_rules : command
  | `(solcore_storage_short_bytes $t:str at $T as $X) => do
    let t := t.getString
    let name (pre : String) : Ident := mkIdentFrom X (Name.mkSimple (pre ++ X.getId.toString))
    let stored := name "Stored"
    let storedMemory := name "StoredMemory"
    let memory := name "Memory"
    let array := name "Array"
    let size := name "Size"
    let law (n : Ident) (part : Name) : Ident := field (field n part) `law
    let std (impl : String) (member : Name) : Ident := implIdent `Sol.Std.std impl member
    let generic (impl : String) (member : Name) : Ident := implIdent `Sol.Std.StorageGeneric impl member
    let memT ← `(TypeSystem.Ty.application
      (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)) $T)
    let canWrite := s!"CanWrite<storage({t}),memory({t})>"
    let canStore := s!"CanStore<storage({t}),memory({t})>"
    let genericWrite := s!"CanWrite<storage(memory({t})),memory({t})>"
    let genericStore := s!"CanStore<storage(memory({t})),memory({t})>"
    elabCommand (← `(solcore_storage_rep at $T as $(name "RepStored")))
    elabCommand (← `(solcore_storage_rep at $memT as $(name "RepStoredMemory")))
    elabCommand (← `(solcore_prepare $(std canWrite `write.definition) as $(field stored `Write)))
    elabCommand (← `(solcore_prepare $(std canStore `store.definition) as $(field stored `Store)
      with evidenceDictionary [discharge $(std canWrite `signature) [] []]))
    elabCommand (← `(solcore_prepare $(std canStore `load.definition) as $(field stored `Load)))
    elabCommand (← `(solcore_prepare $(std s!"StorageCopy<{t}>" `copySlot.definition) as $(field stored `Copy)))
    elabCommand (← `(solcore_prepare $(generic genericWrite `write.definition) as $(field storedMemory `Write)))
    elabCommand (← `(solcore_prepare $(generic genericStore `store.definition) as $(field storedMemory `Store)
      with evidenceDictionary [discharge $(generic genericWrite `signature) [] []]))
    elabCommand (← `(solcore_prepare $(generic genericStore `load.definition) as $(field storedMemory `Load)))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(storage(array($0)),$2),$1>».lookup.definition
      as $(field array `Rvalue) at [$T, $memT, uintTy] with evidenceDictionary
      [discharge $(std canStore `signature) [] [], RepUint.member, $(field size `layout).member]))
    elabCommand (← `(solcore_prepare Sol.Std.std.readStorage.definition as $(field memory `Read) at [$memT]
      with evidenceDictionary [discharge $(generic genericStore `signature) [] []]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ArrayPush<storage(array($0)),$1>».push.definition
      as $(field array `Push) at [$T, $memT] with evidenceDictionary
      [discharge $(std canWrite `signature) [] [], $(field size `layout).member]))
    let body (n : Ident) (part : Name) : CommandElabM Term := `($(field (field n part) `body) p)
    let ev (n : Ident) (part : Name) : Ident := field (field n part) `evidence
    let value (ptr : Term) : CommandElabM Term := `(storageRef Sol.Std.std.memory.id $T $ptr)
    -- A write of the short value memory holds at `src` to the slot `k` of the reference `ref`.
    let write (n : Ident) (ref : Term) (part : Name) (run : TSyntax `tactic) : CommandElabM Unit := do
      elabCommand (← `(
        @[solcore_law] theorem $(law n part) {p : Program} (ext : Sol.Std.program.Extends p) (k src : Word) (h : Heap)
            (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
            (fits : src.val + 64 ≤ wordModulus) :
            CallOutcome (invokeBody p $(← body n part) $(ev n part) [$ref k, $(← value (← `(src)))]) h
              (.ok .unit) (shortStored k src h.evm) := by
          $run:tactic))
    write stored (← `(storedAt $T)) `Write (← `(tactic| solcore_run $(field stored `Write):ident))
    write stored (← `(storedAt $T)) `Store (← `(tactic| solcore_run $(field stored `Store):ident))
    elabCommand (← `(
      @[solcore_law] theorem $(law stored `Load) {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (h : Heap)
          (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
          (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
          CallOutcome (invokeBody p $(← body stored `Load) $(ev stored `Load) [storedAt $T k]) h
            (.ok $(← value (← `(freePtr h.evm)))) (shortLoadState k h.evm) := by
        have load (cells : List Cell) := loadBytes_short ext k (freePtr h.evm) ⟨cells, grow h.evm 96⟩ short fits
        solcore_run $(field stored `Load):ident [shortLoadState, storage_after_grow]))
    elabCommand (← `(
      /-- `StorageCopy.copySlot` copies a short value through memory: a load to the free pointer,
      then a store of what it loaded. -/
      @[solcore_law] theorem $(law stored `Copy) {p : Program} (ext : Sol.Std.program.Extends p) (dst src : Word)
          (h : Heap)
          (short : (h.evm.storage src).bitAnd (Word.ofNatModulo 1) = Word.zero)
          (below : ¬ (Word.ofNatModulo 31 < shortLength (h.evm.storage src)))
          (above : 96 ≤ (freePtr h.evm).val) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
          CallOutcome (invokeBody p $(← body stored `Copy) $(ev stored `Copy) [storedAt $T dst, storedAt $T src]) h
            (.ok .unit) (shortStored dst (freePtr h.evm) (shortLoadState src h.evm)) := by
        have store (cells : List Cell) := $(law stored `Store) ext dst (freePtr h.evm) ⟨cells, shortLoadState src h.evm⟩
          (by simp only [shortLoadState_length src h.evm above fits]; exact below) fits
        solcore_run $(field stored `Copy):ident))
    write storedMemory (← `(storedAt $memT)) `Write
      (← `(tactic| solcore_run $(field storedMemory `Write):ident [storage_constructed $T]))
    write storedMemory (← `(storedAt $memT)) `Store (← `(tactic| solcore_run $(field storedMemory `Store):ident))
    elabCommand (← `(
      @[solcore_law] theorem $(law storedMemory `Load) {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (h : Heap)
          (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
          (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
          CallOutcome (invokeBody p $(← body storedMemory `Load) $(ev storedMemory `Load) [storedAt $memT k]) h
            (.ok $(← value (← `(freePtr h.evm)))) (shortLoadState k h.evm) := by
        solcore_run $(field storedMemory `Load):ident [storage_constructed $T]))
    elabCommand (← `(
      /-- `arr[i]` read at a `uint256` index: `Panic(0x32)` unless `i` is below the length, else the
      element's short value loaded to the free pointer. -/
      @[solcore_law] theorem $(law array `Rvalue) {p : Program} (ext : Sol.Std.program.Extends p) (k i : Word) (h : Heap)
          (short : (h.evm.storage ((arrayData k).add i)).bitAnd (Word.ofNatModulo 1) = Word.zero)
          (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
          let ok := decide (i < h.evm.storage k)
          CallOutcome (invokeBody p $(← body array `Rvalue) $(ev array `Rvalue)
              [.product (storedAt (arrayType $T) k) (uintValue i)]) h
            (panicUnless ok (Word.ofNatModulo 0x32) $(← value (← `(freePtr h.evm))))
            (panicStateUnless ok (Word.ofNatModulo 0x32) h.evm (shortLoadState ((arrayData k).add i) (hashWordMemory k h.evm))) := by
        dsimp only
        have load (cells : List Cell) := $(law stored `Load) ext ((arrayData k).add i) ⟨cells, hashWordMemory k h.evm⟩ short
          (by simp only [freePtr_hashWordMemory]; exact fits)
        solcore_index_run $(field array `Rvalue):ident [freePtr_hashWordMemory] at i < h.evm.storage k))
    elabCommand (← `(
      /-- `readStorage` at `memory(t)`, StorageGeneric's handle: the short value loaded to the free
      pointer. -/
      @[solcore_law] theorem $(law memory `Read) {p : Program} (ext : Sol.Std.program.Extends p) (k : Word) (h : Heap)
          (short : (h.evm.storage k).bitAnd (Word.ofNatModulo 1) = Word.zero)
          (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
          CallOutcome (applyFunction p $(field (field memory `Read) `instantiation) $(ev memory `Read) [storedAt $memT k]) h
            (.ok $(← value (← `(freePtr h.evm)))) (shortLoadState k h.evm) := by
        solcore_run $(field memory `Read):ident))
    elabCommand (← `(
      /-- `push`: `Panic(0x41)` at the largest length, else the length grows and the short value
      memory holds at `src` goes to the new last element. -/
      @[solcore_law] theorem $(law array `Push) {p : Program} (ext : Sol.Std.program.Extends p) (k src : Word) (h : Heap)
          (short : ¬ (Word.ofNatModulo 31 < Evm.readWord h.evm.memory src.val))
          (above : 32 ≤ src.val) (fits : src.val + 64 ≤ wordModulus) :
          let ok := decide (h.evm.storage k ≠ Word.maximum)
          CallOutcome (invokeBody p $(← body array `Push) $(ev array `Push)
              [storedAt (arrayType $T) k, $(← value (← `(src)))]) h
            (panicUnless ok (Word.ofNatModulo 0x41) .unit)
            (panicStateUnless ok (Word.ofNatModulo 0x41) h.evm (pushStoredState k src h.evm)) := by
        dsimp only
        have write (cells : List Cell) := $(law stored `Write) ext ((arrayData k).add (h.evm.storage k)) src
          ⟨cells, hashWordMemory k (resizeState k ((h.evm.storage k).add (Word.ofNatModulo 1)) h.evm)⟩
          (by simpa only [readWord_pushed _ _ _ _ above] using short) fits
        by_cases full : h.evm.storage k = Word.maximum <;>
          solcore_run $(field array `Push):ident [panicUnless, panicStateUnless, pushStoredState, full, uint_constructed]))

solcore_storage_short_bytes "string" at stringTy as String
solcore_storage_short_bytes "bytes" at bytesTy as Bytes

/-! The names before plan V, kept until V10: the word helpers' laws are `WordHelpers`', and
`memref`'s at `uint256` and `bytes32` are `solcore_memory_array`'s (`MemoryArrays`). -/

@[deprecated borWord_law (since := "2026-12-12")]
theorem bytesBorWord_law : type_of% @borWord_law := @borWord_law
@[deprecated wordBor_law (since := "2026-12-12")]
theorem bytesBor_law : type_of% @wordBor_law := @wordBor_law
@[deprecated memWriteUint_law (since := "2026-12-12")]
theorem MemrefUint.Write.law : type_of% @memWriteUint_law := @memWriteUint_law
@[deprecated memLoadUint_law (since := "2026-12-12")]
theorem MemrefUint.Load.law : type_of% @memLoadUint_law := @memLoadUint_law
@[deprecated memStoreUint_law (since := "2026-12-12")]
theorem MemrefUint.Store.law : type_of% @memStoreUint_law := @memStoreUint_law
@[deprecated memWriteBytes32_law (since := "2026-12-12")]
theorem MemrefBytes32.Write.law : type_of% @memWriteBytes32_law := @memWriteBytes32_law
@[deprecated memLoadBytes32_law (since := "2026-12-12")]
theorem MemrefBytes32.Load.law : type_of% @memLoadBytes32_law := @memLoadBytes32_law
@[deprecated memStoreBytes32_law (since := "2026-12-12")]
theorem MemrefBytes32.Store.law : type_of% @memStoreBytes32_law := @memStoreBytes32_law

end Solcore.Prove.StdLaws
