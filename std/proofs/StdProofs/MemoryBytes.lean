import StdProofs.Memory
import StdProofs.ABI.Reader

/-! Memory bytes: `strlen`, the bounded memory reader `MemoryWordReader` (`read`, `advance`,
`copyToMem`) with `memory(bytes)`'s `getWordReader`, `memory_ref` (`len`, `ptr`, `encodeInto`),
the memory encodings of `bytes32`, `memory(bytes)` and `empty`, `slice_` and `truncate` at
`memory_ref` and `memory(bytes)`, and `to_bytes` and `concat` at `memory_ref`.

A reader's range check fails with `ABIInputTruncated()` (`truncatedSelector`), as the calldata
reader's does; `slice_` and `truncate` past the input's size fail with `OutOfBounds()`. `mcopy`
writes the bytes it read before writing (`copyState`). -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

-- `MemoryWordReader(ptr, end)`: the next word's address and the exclusive end.
solcore_data memoryReader : Word → Word → Value := fun ptr last =>
  .constructed ⟨⟨Sol.Std.std.MemoryWordReader.id, 0⟩, [], [.word, .word],
    TypeSystem.Ty.nominal Sol.Std.std.MemoryWordReader.id []⟩ [.word ptr, .word last]
-- `memory_ref(ptr, len)`: the memory area `[ptr, ptr + len)`.
solcore_data memoryRef : Word → Word → Value := fun ptr len =>
  .constructed ⟨⟨Sol.Std.std.memory_ref.id, 0⟩, [], [.word, .word],
    TypeSystem.Ty.nominal Sol.Std.std.memory_ref.id []⟩ [.word ptr, .word len]
/-- A `memory_ref` as the code builds it, folded back to `memoryRef`. -/
theorem memoryRef_fold (a b : Word) :
    Value.constructed ⟨⟨Sol.Std.std.memory_ref.id, 0⟩, [],
      [TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word),
        TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word)],
      TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory_ref.id)⟩
      [.word a, .word b] = memoryRef a b := rfl
-- `empty(size)`: `size` zero bytes.
solcore_data emptyArea : Word → Value := wrapped Sol.Std.std.empty.id

local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy

solcore_prepare Sol.Std.opcodes.mcopy.definition as MemMcopy
solcore_prepare Sol.Std.std.strlen.definition as MemStrlen
solcore_prepare Sol.Std.std.«impl#WordReader<MemoryWordReader>».read.definition as MemReaderRead
solcore_prepare Sol.Std.std.«impl#WordReader<MemoryWordReader>».advance.definition as MemReaderAdvance
solcore_prepare Sol.Std.std.«impl#WordReader<MemoryWordReader>».copyToMem.definition as MemReaderCopy
solcore_prepare Sol.Std.std.«impl#HasWordReader<memory(bytes),MemoryWordReader>».getWordReader.definition as MemGetReader
solcore_prepare Sol.Std.std.«impl#MemorySize<memory_ref>».len.definition as MemRefLen
solcore_prepare Sol.Std.std.«impl#MemoryPointer<memory_ref>».ptr.definition as MemRefPtr
solcore_prepare Sol.Std.std.«impl#MemoryEncode<memory_ref>».encodeInto.definition as MemRefEncode
solcore_prepare Sol.Std.std.«impl#MemorySize<bytes32>».len.definition as MemBytes32Len
solcore_prepare Sol.Std.std.«impl#MemoryEncode<bytes32>».encodeInto.definition as MemBytes32Encode
solcore_prepare Sol.Std.std.«impl#MemoryEncode<memory(bytes)>».encodeInto.definition as MemBytesEncode
solcore_prepare Sol.Std.std.«impl#MemorySize<empty>».len.definition as MemEmptyLen
solcore_prepare Sol.Std.std.«impl#MemoryEncode<empty>».encodeInto.definition as MemEmptyEncode

-- `memory_ref` and `memory(bytes)` as types.
solcore_data memoryRefTy : TypeSystem.Ty := .nominal Sol.Std.std.memory_ref.id []
solcore_data memBytesTy : TypeSystem.Ty := .nominal Sol.Std.std.memory.id [bytesTy]
-- The `MemorySize`, `MemoryPointer` and `MemoryEncode` evidence of `memory_ref` and `memory(bytes)`.
solcore_data refSize : TraitEvidence := discharge Sol.Std.std.«impl#MemorySize<memory_ref>».signature [] []
solcore_data refPointer : TraitEvidence := discharge Sol.Std.std.«impl#MemoryPointer<memory_ref>».signature [] []
solcore_data refEncode : TraitEvidence := discharge Sol.Std.std.«impl#MemoryEncode<memory_ref>».signature [] []
solcore_data bytesSize : TraitEvidence := discharge Sol.Std.std.«impl#MemorySize<memory(bytes)>».signature [] []
solcore_data bytesPointer : TraitEvidence := discharge Sol.Std.std.«impl#MemoryPointer<memory(bytes)>».signature [] []

solcore_prepare Sol.Std.std.slice_.definition as MemSliceRef at [memoryRefTy]
  with evidenceDictionary [refSize, refPointer]
solcore_prepare Sol.Std.std.slice_.definition as MemSliceBytes at [memBytesTy]
  with evidenceDictionary [bytesSize, bytesPointer]
solcore_prepare Sol.Std.std.truncate.definition as MemTruncateRef at [memoryRefTy]
  with evidenceDictionary [refSize, refPointer]
solcore_prepare Sol.Std.std.truncate.definition as MemTruncateBytes at [memBytesTy]
  with evidenceDictionary [bytesSize, bytesPointer]
solcore_prepare Sol.Std.std.to_bytes.definition as MemToBytesRef at [memoryRefTy]
  with evidenceDictionary [refSize, refEncode]
solcore_prepare Sol.Std.std.concat.definition as MemConcatRef at [memoryRefTy, memoryRefTy]
  with evidenceDictionary [refSize, refEncode, refSize, refEncode]

/-- `OutOfBounds()`, the error of a `slice_` or `truncate` past the input's size. -/
abbrev outOfBoundsSelector := Word.ofNatModulo 0xb4120f14

/-- Memory after `mcopy(dst, src, n)`: the `n` bytes at `src` written at `dst`, the extent grown
past the farther end; a zero-length copy leaves the state as it was. -/
def copyState (s : Evm.State) (dst src n : Nat) : Evm.State :=
  if n = 0 then s
  else { s with memory := Evm.writeBytes s.memory dst (Evm.readBytes s.memory src n),
                memorySize := Evm.expandedSize s.memorySize (max dst src + n) }

theorem mcopy_step (dst src n : Word) (s : Evm.State) (fits : max dst.val src.val + n.val ≤ wordModulus) :
    Evm.mcopy dst src n s = .next none (copyState s dst.val src.val n.val) := by
  by_cases zero : n.val = 0
  · simp [Evm.mcopy, Evm.withMemory, copyState, zero, Evm.readBytes]
  · simp [Evm.mcopy, Evm.withMemory, copyState, zero, fits]

/-- `a ≤ ~0 - b`, std's check that `a + b` does not wrap. -/
theorem le_maximum_sub (a b : Word) : a ≤ Word.maximum.sub b ↔ a.val + b.val < wordModulus := by
  have mx : Word.maximum.val = wordModulus - 1 := rfl
  have hb : b ≤ Word.maximum := Fin.le_def.mpr (by have := b.isLt; rw [mx]; omega)
  have sub : (Word.maximum.sub b).val = Word.maximum.val - b.val := Fin.sub_val_of_le hb
  change a.val ≤ (Word.maximum.sub b).val ↔ _
  rw [sub, mx]
  have := b.isLt
  omega

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem memMcopy_law (d o n : Word) (h : Heap) final (step : Evm.mcopy d o n h.evm = .next none final) :
    CallOutcome (applyFunction p MemMcopy.instantiation [] [.word d, .word o, .word n]) h (.ok .unit) final := by
  solcore_opcode MemMcopy at 0 [step]

theorem memMcopy_copies (d o n : Word) (h : Heap) (fits : max d.val o.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p MemMcopy.instantiation [] [.word d, .word o, .word n]) h (.ok .unit)
      (copyState h.evm d.val o.val n.val) :=
  memMcopy_law ext d o n h _ (mcopy_step d o n h.evm fits)

/-- `strlen(s)` is the length word of the string at `s`. -/
@[solcore_law] theorem memStrlen_law (s : Word) (h : Heap) (room : s.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p MemStrlen.instantiation [] [RepMemoryString.encode s]) h
      (.ok (.word (Evm.readWord h.evm.memory s.val))) (grow h.evm (s.val + 32)) := by
  have load (h : Heap) := mload_law ext s h room
  solcore_run MemStrlen [RepMemoryString.encode, storageRef]

/-- `read` loads the word at the reader when it ends at or before the reader's end. -/
@[solcore_law] theorem memReaderRead_law (ptr last : Word) (h : Heap) (bound : ptr.val + 32 ≤ last.val) :
    CallOutcome (invokeBody p (MemReaderRead.body p) [] [memoryReader ptr last]) h
      (.ok (.word (Evm.readWord h.evm.memory ptr.val))) (grow h.evm (ptr.val + 32)) := by
  have room : ptr.val + 32 ≤ wordModulus := by have := last.isLt; omega
  have load (h : Heap) := mload_law ext ptr h room
  have checked (cells : List Cell) := checkReaderRange_law ext ptr last (Word.ofNatModulo 32) ⟨cells, h.evm⟩ bound
  solcore_run MemReaderRead [memoryReader]

@[solcore_law] theorem memReaderRead_truncated (ptr last : Word) (h : Heap) (short : last.val < ptr.val + 32) :
    CallOutcome (invokeBody p (MemReaderRead.body p) [] [memoryReader ptr last]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) :=
    checkReaderRange_truncated ext ptr last (Word.ofNatModulo 32) ⟨cells, h.evm⟩ short
  solcore_run MemReaderRead [memoryReader]

/-- `advance` moves the reader by `off` within its end. -/
@[solcore_law] theorem memReaderAdvance_law (ptr last off : Word) (h : Heap) (bound : ptr.val + off.val ≤ last.val) :
    CallOutcome (invokeBody p (MemReaderAdvance.body p) [] [memoryReader ptr last, .word off]) h
      (.ok (memoryReader (ptr.add off) last)) h.evm := by
  have checked (cells : List Cell) := checkReaderRange_law ext ptr last off ⟨cells, h.evm⟩ bound
  solcore_run MemReaderAdvance [memoryReader]

@[solcore_law] theorem memReaderAdvance_truncated (ptr last off : Word) (h : Heap) (short : last.val < ptr.val + off.val) :
    CallOutcome (invokeBody p (MemReaderAdvance.body p) [] [memoryReader ptr last, .word off]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr last off ⟨cells, h.evm⟩ short
  solcore_run MemReaderAdvance [memoryReader]

/-- `copyToMem` copies `cnt` bytes from the reader to `dst` within the reader's end. -/
@[solcore_law] theorem memReaderCopy_law (ptr last dst cnt : Word) (h : Heap) (bound : ptr.val + cnt.val ≤ last.val)
    (fits : dst.val + cnt.val ≤ wordModulus) :
    CallOutcome (invokeBody p (MemReaderCopy.body p) [] [memoryReader ptr last, .word dst, .word cnt]) h
      (.ok .unit) (copyState h.evm dst.val ptr.val cnt.val) := by
  have checked (cells : List Cell) := checkReaderRange_law ext ptr last cnt ⟨cells, h.evm⟩ bound
  have copy (cells : List Cell) := memMcopy_copies ext dst ptr cnt ⟨cells, h.evm⟩
    (by have := last.isLt; simp only [Nat.max_def]; split <;> omega)
  solcore_run MemReaderCopy [memoryReader]

@[solcore_law] theorem memReaderCopy_truncated (ptr last dst cnt : Word) (h : Heap) (short : last.val < ptr.val + cnt.val) :
    CallOutcome (invokeBody p (MemReaderCopy.body p) [] [memoryReader ptr last, .word dst, .word cnt]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have checked (cells : List Cell) := checkReaderRange_truncated ext ptr last cnt ⟨cells, h.evm⟩ short
  solcore_run MemReaderCopy [memoryReader]

/-- `memory(bytes)`'s reader spans the bytes after the length word, when their end does not wrap. -/
@[solcore_law] theorem memGetReader_law (base : Word) (h : Heap)
    (ok : base.val + 32 + (Evm.readWord h.evm.memory base.val).val < wordModulus) :
    CallOutcome (invokeBody p (MemGetReader.body p) [] [memBytes base]) h
      (.ok (memoryReader (base.add (Word.ofNatModulo 32))
        ((base.add (Word.ofNatModulo 32)).add (Evm.readWord h.evm.memory base.val))))
      (grow h.evm (base.val + 32)) := by
  have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have room : base.val + 32 ≤ wordModulus := by omega
  have load (h : Heap) := mload_law ext base h room
  have start : (base.add (Word.ofNatModulo 32)).val = base.val + 32 := cursor_add_val base _ (by omega)
  have first : base ≤ Word.maximum.sub (Word.ofNatModulo 32) := (le_maximum_sub _ _).mpr (by omega)
  have second : Evm.readWord h.evm.memory base.val ≤ Word.maximum.sub (base.add (Word.ofNatModulo 32)) :=
    (le_maximum_sub _ _).mpr (by rw [start]; omega)
  solcore_run MemGetReader [memoryReader, first, second, guardedResult, guardedState]

/-- The base's length word would end past `2^256`: `ABIInputTruncated()` before the load. -/
@[solcore_law] theorem memGetReader_base (base : Word) (h : Heap) (over : wordModulus ≤ base.val + 32) :
    CallOutcome (invokeBody p (MemGetReader.body p) [] [memBytes base]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) := by
  have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have first : ¬ base ≤ Word.maximum.sub (Word.ofNatModulo 32) := fun le => by
    have := (le_maximum_sub _ _).mp le; exact absurd over (by omega)
  solcore_run MemGetReader [first, guardedResult, guardedState]

/-- The bytes would end past `2^256`: `ABIInputTruncated()` after the load. -/
@[solcore_law] theorem memGetReader_length (base : Word) (h : Heap) (inside : base.val + 32 < wordModulus)
    (over : wordModulus ≤ base.val + 32 + (Evm.readWord h.evm.memory base.val).val) :
    CallOutcome (invokeBody p (MemGetReader.body p) [] [memBytes base]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector (grow h.evm (base.val + 32))) := by
  have load (h : Heap) := mload_law ext base h (by omega)
  have start : (base.add (Word.ofNatModulo 32)).val = base.val + 32 := cursor_add_val base _ inside
  have first : base ≤ Word.maximum.sub (Word.ofNatModulo 32) := (le_maximum_sub _ _).mpr inside
  have second : ¬ Evm.readWord h.evm.memory base.val ≤ Word.maximum.sub (base.add (Word.ofNatModulo 32)) :=
    fun le => by have := (le_maximum_sub _ _).mp le; rw [start] at this; omega
  solcore_run MemGetReader [first, second, guardedResult, guardedState]

/-- `memory_ref(ptr, len)`'s size is `len`. -/
@[solcore_law] theorem memRefLen_law (ptr len : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemRefLen.body p) [] [memoryRef ptr len]) h (.ok (.word len)) h.evm := by
  solcore_run MemRefLen [memoryRef]

/-- `memory_ref(ptr, len)`'s pointer is `ptr`. -/
@[solcore_law] theorem memRefPtr_law (ptr len : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemRefPtr.body p) [] [memoryRef ptr len]) h (.ok (.word ptr)) h.evm := by
  solcore_run MemRefPtr [memoryRef]

/-- Encoding `memory_ref(ptr, len)` copies its `len` bytes to the target. -/
@[solcore_law] theorem memRefEncode_law (ptr len target : Word) (h : Heap)
    (fits : max target.val ptr.val + len.val ≤ wordModulus) :
    CallOutcome (invokeBody p (MemRefEncode.body p) [] [memoryRef ptr len, .word target]) h
      (.ok .unit) (copyState h.evm target.val ptr.val len.val) := by
  have copy (cells : List Cell) := memMcopy_copies ext target ptr len ⟨cells, h.evm⟩ fits
  solcore_run MemRefEncode [memoryRef]

/-- A `bytes32` takes 32 bytes. -/
@[solcore_law] theorem memBytes32Len_law (v : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemBytes32Len.body p) [] [RepBytes32.encode v]) h
      (.ok (.word (Word.ofNatModulo 32))) h.evm := by
  solcore_run MemBytes32Len

/-- Encoding a `bytes32` stores its word at the target. -/
@[solcore_law] theorem memBytes32Encode_law (v target : Word) (h : Heap) (room : target.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemBytes32Encode.body p) [] [RepBytes32.encode v, .word target]) h
      (.ok .unit) (storeAt h.evm target.val v) := by
  have store (h : Heap) := mstore_law ext target v h room
  solcore_run MemBytes32Encode

/-- Encoding `memory(bytes)` copies its bytes, without the length word, to the target. -/
@[solcore_law] theorem memBytesEncode_law (v target : Word) (h : Heap) (inside : v.val + 32 < wordModulus)
    (fits : max target.val (v.val + 32) + (Evm.readWord h.evm.memory v.val).val ≤ wordModulus) :
    CallOutcome (invokeBody p (MemBytesEncode.body p) [] [memBytes v, .word target]) h
      (.ok .unit) (copyState (grow h.evm (v.val + 32)) target.val (v.val + 32) (Evm.readWord h.evm.memory v.val).val) := by
  have load (h : Heap) := mload_law ext v h (by omega)
  have start : (v.add (Word.ofNatModulo 32)).val = v.val + 32 := cursor_add_val v _ inside
  have copy (cells : List Cell) := memMcopy_copies ext target (v.add (Word.ofNatModulo 32))
    (Evm.readWord h.evm.memory v.val) ⟨cells, grow h.evm (v.val + 32)⟩ (by rw [start]; exact fits)
  simp only [start] at copy
  solcore_run MemBytesEncode

/-- `empty(size)` takes `size` bytes. -/
@[solcore_law] theorem memEmptyLen_law (size : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemEmptyLen.body p) [] [emptyArea size]) h (.ok (.word size)) h.evm := by
  solcore_run MemEmptyLen [emptyArea, wrapped]

/-- Encoding `empty(size)` writes `size` zeros at the target. -/
@[solcore_law] theorem memEmptyEncode_law (size target : Word) (h : Heap)
    (short : h.evm.call.calldata.length < wordModulus) (fits : target.val + size.val ≤ wordModulus) :
    CallOutcome (invokeBody p (MemEmptyEncode.body p) [] [emptyArea size, .word target]) h
      (.ok .unit) (zeroFill h.evm target.val size.val) := by
  solcore_run MemEmptyEncode [emptyArea, wrapped]

/-- `slice_(memory_ref(ptr, len), start)` drops the first `start` bytes; past `len` it fails with
`OutOfBounds()`. -/
@[solcore_law] theorem memSliceRef_law (ptr len start : Word) (h : Heap) :
    let ok := decide (len ≥ start)
    CallOutcome (applyFunction p MemSliceRef.instantiation MemSliceRef.evidence [memoryRef ptr len, .word start]) h
      (guardedResult ok (memoryRef (ptr.add start) (len.sub start)) outOfBoundsSelector)
      (guardedState ok outOfBoundsSelector h.evm) := by
  dsimp only
  by_cases ok : len ≥ start <;> solcore_run MemSliceRef [ok, memoryRef_fold, guardedResult, guardedState]

/-- `slice_(b, start)` of `memory(bytes)` at `v`: the bytes after the length word, less the first
`start`. -/
@[solcore_law] theorem memSliceBytes_law (v start : Word) (h : Heap) (room : v.val + 32 ≤ wordModulus) :
    let len := Evm.readWord h.evm.memory v.val
    let ok := decide (len ≥ start)
    CallOutcome (applyFunction p MemSliceBytes.instantiation MemSliceBytes.evidence [memBytes v, .word start]) h
      (guardedResult ok (memoryRef ((v.add (Word.ofNatModulo 32)).add start) (len.sub start)) outOfBoundsSelector)
      (guardedState ok outOfBoundsSelector (grow h.evm (v.val + 32))) := by
  dsimp only
  by_cases ok : Evm.readWord h.evm.memory v.val ≥ start <;>
    solcore_run MemSliceBytes [ok, memoryRef_fold, guardedResult, guardedState]

/-- `truncate(memory_ref(ptr, len), end)` keeps the first `end` bytes; past `len` it fails with
`OutOfBounds()`. -/
@[solcore_law] theorem memTruncateRef_law (ptr len last : Word) (h : Heap) :
    let ok := decide (len ≥ last)
    CallOutcome (applyFunction p MemTruncateRef.instantiation MemTruncateRef.evidence [memoryRef ptr len, .word last]) h
      (guardedResult ok (memoryRef ptr last) outOfBoundsSelector) (guardedState ok outOfBoundsSelector h.evm) := by
  dsimp only
  by_cases ok : len ≥ last <;> solcore_run MemTruncateRef [ok, memoryRef_fold, guardedResult, guardedState]

/-- `truncate(b, end)` of `memory(bytes)` at `v`: the first `end` bytes after the length word. -/
@[solcore_law] theorem memTruncateBytes_law (v last : Word) (h : Heap) (room : v.val + 32 ≤ wordModulus) :
    let ok := decide (Evm.readWord h.evm.memory v.val ≥ last)
    CallOutcome (applyFunction p MemTruncateBytes.instantiation MemTruncateBytes.evidence [memBytes v, .word last]) h
      (guardedResult ok (memoryRef (v.add (Word.ofNatModulo 32)) last) outOfBoundsSelector)
      (guardedState ok outOfBoundsSelector (grow h.evm (v.val + 32))) := by
  dsimp only
  by_cases ok : Evm.readWord h.evm.memory v.val ≥ last <;>
    solcore_run MemTruncateBytes [ok, memoryRef_fold, guardedResult, guardedState]

/-- `to_bytes(memory_ref(ptr, len))` allocates `32 + len` bytes, writes the length word and copies
the area after it. -/
@[solcore_law] theorem memToBytesRef_law (ptr len : Word) (h : Heap)
    (ok : (freePtr h.evm).val + 32 + len.val < wordModulus) (src : ptr.val + len.val ≤ wordModulus) :
    CallOutcome (applyFunction p MemToBytesRef.instantiation MemToBytesRef.evidence [memoryRef ptr len]) h
      (.ok (memBytes (freePtr h.evm)))
      (copyState (storeAt (allocState true ((Word.ofNatModulo 32).add len) h.evm) (freePtr h.evm).val len)
        ((freePtr h.evm).val + 32) ptr.val len.val) := by
  have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have size : ((Word.ofNatModulo 32).add len).val = 32 + len.val := by
    rw [cursor_add_val _ _ (by rw [w32]; omega), w32]
  have fits : AddFits (freePtr h.evm) ((Word.ofNatModulo 32).add len) := (addFits_iff _ _).mpr (by omega)
  have tgt : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 :=
    cursor_add_val _ _ (by omega)
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) len
    ⟨cells, allocState true ((Word.ofNatModulo 32).add len) h.evm⟩ (by omega)
  have efits : max ((freePtr h.evm).add (Word.ofNatModulo 32)).val ptr.val + len.val ≤ wordModulus := by
    rw [tgt]; simp only [Nat.max_def]; split <;> omega
  solcore_run MemToBytesRef [fits, allocResult, tgt]

/-- `concat(memory_ref(px, lx), memory_ref(py, ly))` allocates `32 + lx + ly` bytes, writes the
length word and copies both areas after it. -/
@[solcore_law] theorem memConcatRef_law (px lx py ly : Word) (h : Heap)
    (ok : (freePtr h.evm).val + 32 + lx.val + ly.val < wordModulus)
    (srcx : px.val + lx.val ≤ wordModulus) (srcy : py.val + ly.val ≤ wordModulus) :
    CallOutcome (applyFunction p MemConcatRef.instantiation MemConcatRef.evidence [memoryRef px lx, memoryRef py ly]) h
      (.ok (memBytes (freePtr h.evm)))
      (copyState
        (copyState (storeAt (allocState true (((Word.ofNatModulo 32).add lx).add ly) h.evm) (freePtr h.evm).val (lx.add ly))
          ((freePtr h.evm).val + 32) px.val lx.val)
        ((freePtr h.evm).val + 32 + lx.val) py.val ly.val) := by
  have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have one : ((Word.ofNatModulo 32).add lx).val = 32 + lx.val := by
    rw [cursor_add_val _ _ (by rw [w32]; omega), w32]
  have size : (((Word.ofNatModulo 32).add lx).add ly).val = 32 + lx.val + ly.val := by
    rw [cursor_add_val _ _ (by rw [one]; omega), one]
  have fits : AddFits (freePtr h.evm) (((Word.ofNatModulo 32).add lx).add ly) := (addFits_iff _ _).mpr (by omega)
  have tgt : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 :=
    cursor_add_val _ _ (by omega)
  have tgt2 : (((freePtr h.evm).add (Word.ofNatModulo 32)).add lx).val = (freePtr h.evm).val + 32 + lx.val := by
    rw [← tgt]; exact cursor_add_val _ _ (by omega)
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) (lx.add ly)
    ⟨cells, allocState true (((Word.ofNatModulo 32).add lx).add ly) h.evm⟩ (by omega)
  have efitsx : max ((freePtr h.evm).add (Word.ofNatModulo 32)).val px.val + lx.val ≤ wordModulus := by
    rw [tgt]; simp only [Nat.max_def]; split <;> omega
  have efitsy : max (((freePtr h.evm).add (Word.ofNatModulo 32)).add lx).val py.val + ly.val ≤ wordModulus := by
    rw [tgt2]; simp only [Nat.max_def]; split <;> omega
  solcore_run MemConcatRef [fits, allocResult, tgt, tgt2]

end

end Solcore.Prove.StdLaws
