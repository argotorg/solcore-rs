import StdProofs.MemoryBytes
import StdProofs.Hashes

/-!
# `concat` at `bytes32` arguments

`concat(x, y)` allocates `32 + len(x) + len(y)` bytes at the free pointer, writes the length, then
`x`'s and `y`'s encodings (std.sol). This module proves it at the two shapes EIP-712 struct hashes
use: two `bytes32` (`concatWords_law`), and a `bytes32` followed by a `memory<bytes>`
(`concatWordBytes_law`). The laws give the state as a term; `BytesAt m o bs` says what a reader
needs from it: memory holds a `memory<bytes>` at `o` with the bytes `bs`. `concatWords_bytesAt` and
`concatWordBytes_bytesAt` give `BytesAt` of the result (`a`'s 32 bytes, then `b`'s or `y`'s), the
`_freePtr` lemmas where the free pointer is after it, and `keccakBytes_bytesAt` restates std's
`keccak256_` at `memory<bytes>` (`keccak_bytes_law`) from `BytesAt`: the hash of `bs`.

The laws take their `encodeInto` steps as instances with the target's room proved first: the
registered `memBytes32Encode_law` and `memBytesEncode_law` do not fire from inside `concat`, whose
targets are sums the run cannot bound by itself. The laws are not registered for the same reason;
a caller passes them with their premises (see `tests/proofs/std-e2e`'s `Eip712`).
-/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy
local notation "b32Ty" => TypeSystem.Ty.nominal Sol.Std.std.bytes32.id []

-- The `MemorySize` and `MemoryEncode` evidence of `bytes32`, and `MemoryEncode` of `memory(bytes)`.
solcore_data bytes32Size : TraitEvidence := implEvidence Sol.Std.std.«impl#MemorySize<bytes32>».signature [] []
solcore_data bytes32Encode : TraitEvidence := implEvidence Sol.Std.std.«impl#MemoryEncode<bytes32>».signature [] []
solcore_data bytesEncode : TraitEvidence := implEvidence Sol.Std.std.«impl#MemoryEncode<memory(bytes)>».signature [] []

solcore_prepare Sol.Std.std.concat.definition as ConcatWords at [b32Ty, b32Ty]
  with evidenceDictionary [bytes32Size, bytes32Encode, bytes32Size, bytes32Encode]
solcore_prepare Sol.Std.std.concat.definition as ConcatWordBytes at [b32Ty, memBytesTy]
  with evidenceDictionary [bytes32Size, bytes32Encode, bytesSize, bytesEncode]


/-! ## Memory holding bytes -/

/-- Memory holds a `memory<bytes>` at `o` with the contents `bs`: its length word, then the bytes. -/
structure BytesAt (m : Nat → Evm.Byte) (o : Nat) (bs : Evm.Bytes) : Prop where
  length : Evm.readWord m o = Word.ofNatModulo bs.length
  bytes : Evm.readBytes m (o + 32) bs.length = bs

/-- A read of `n + k` bytes is the read of `n`, then of `k` after them. -/
theorem readBytes_split (m : Nat → Evm.Byte) (o n k : Nat) :
    Evm.readBytes m o (n + k) = Evm.readBytes m o n ++ Evm.readBytes m (o + n) k := by
  simp [Evm.readBytes, List.range_add, Nat.add_assoc]

/-- Adding two small literals adds them. -/
theorem ofNatModulo_add (m n : Nat) (fits : m + n < wordModulus) :
    (Word.ofNatModulo m).add (Word.ofNatModulo n) = Word.ofNatModulo (m + n) := by
  apply Fin.ext
  simp only [Word.add, Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (show m < wordModulus by omega), Nat.mod_eq_of_lt (show n < wordModulus by omega)]

/-- `mcopy` puts the source's bytes at the destination. -/
theorem readBytes_copyState_dst (s : Evm.State) (d src n : Nat) :
    Evm.readBytes (copyState s d src n).memory d n = Evm.readBytes s.memory src n := by
  unfold copyState
  split
  · next zero => subst zero; rfl
  · have copied := Evm.readBytes_writeBytes s.memory d (Evm.readBytes s.memory src n)
    rwa [Evm.readBytes_length] at copied

/-- Bytes outside the destination are unchanged by `mcopy`. -/
theorem readBytes_copyState_disjoint (s : Evm.State) (d src n o k : Nat) (apart : o + k ≤ d ∨ d + n ≤ o) :
    Evm.readBytes (copyState s d src n).memory o k = Evm.readBytes s.memory o k := by
  unfold copyState
  split
  · rfl
  · exact Evm.readBytes_writeBytes_disjoint _ _ _ _ _ (by simpa using apart)

theorem readWord_copyState_disjoint (s : Evm.State) (d src n o : Nat) (apart : o + 32 ≤ d ∨ d + n ≤ o) :
    Evm.readWord (copyState s d src n).memory o = Evm.readWord s.memory o := by
  unfold Evm.readWord
  rw [readBytes_copyState_disjoint s d src n o 32 apart]


/-! ## The two shapes -/

/-- The state `concat(a, b)` of two `bytes32` leaves: 96 bytes allocated at the free pointer, the
length 64, then `a` and `b`. -/
def concatWordsState (a b : Word) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (storeAt (allocState true (Word.ofNatModulo 96) s) (freePtr s).val (Word.ofNatModulo 64))
    ((freePtr s).val + 32) a) ((freePtr s).val + 64) b

/-- The state `concat(a, y)` leaves for a `bytes32` `a` and the `memory<bytes>` `y` at `o`, whose
length word is `L`: `64 + L` bytes allocated at the free pointer, the length `32 + L`, then `a`, then
`L` bytes copied from `o + 32` as they stand after those writes. -/
def concatWordBytesState (a o : Word) (s : Evm.State) : Evm.State :=
  let L := Evm.readWord s.memory o.val
  copyState (grow (storeAt (storeAt (allocState true ((Word.ofNatModulo 64).add L) (grow s (o.val + 32)))
      (freePtr s).val ((Word.ofNatModulo 32).add L)) ((freePtr s).val + 32) a) (o.val + 32))
    ((freePtr s).val + 64) (o.val + 32) L.val

/-- After `concat` of two `bytes32`, the result holds their 64 bytes. -/
theorem concatWords_bytesAt (a b : Word) (s : Evm.State) :
    BytesAt (concatWordsState a b s).memory (freePtr s).val (Evm.wordBytes a ++ Evm.wordBytes b) := by
  simp only [concatWordsState, storeAt, allocState, ite_true]
  constructor
  · rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
      Evm.readWord_writeWord]
    simp
  · simp only [List.length_append, Evm.wordBytes_length]
    rw [readBytes_split _ _ 32 32, Evm.readBytes_writeWord_disjoint _ _ _ _ _ (by omega), readBytes_writeWord,
      show (freePtr s).val + 32 + 32 = (freePtr s).val + 64 by omega, readBytes_writeWord]

/-- `concat` of two `bytes32` adds 96 to the free pointer in word arithmetic. -/
theorem concatWords_freePtr (a b : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val) :
    freePtr (concatWordsState a b s) = (freePtr s).add (Word.ofNatModulo 96) := by
  simp only [freePtr, concatWordsState, storeAt, allocState, ite_true, grow]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by simp only [freePtr] at low; omega),
    Evm.readWord_writeWord_disjoint _ _ _ _ (by simp only [freePtr] at low; omega),
    Evm.readWord_writeWord_disjoint _ _ _ _ (by simp only [freePtr] at low; omega), Evm.readWord_writeWord]

/-- After `concat(a, y)`, the result holds `a`'s 32 bytes then `y`'s, when `y` lies below the free
pointer and above the scratch words. -/
theorem concatWordBytes_bytesAt (a o : Word) (s : Evm.State) (bs : Evm.Bytes) (holds : BytesAt s.memory o.val bs)
    (low : 96 ≤ o.val) (below : o.val + 32 + bs.length ≤ (freePtr s).val) :
    BytesAt (concatWordBytesState a o s).memory (freePtr s).val (Evm.wordBytes a ++ bs) := by
  have len : (Word.ofNatModulo bs.length : Word).val = bs.length := Nat.mod_eq_of_lt (by omega)
  simp only [concatWordBytesState, holds.length, len]
  constructor
  · rw [readWord_copyState_disjoint _ _ _ _ _ (by omega)]
    simp only [storeAt, allocState, ite_true, grow]
    rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord, ofNatModulo_add _ _ (by omega)]
    simp
  · simp only [List.length_append, Evm.wordBytes_length]
    rw [readBytes_split _ _ 32 bs.length, readBytes_copyState_disjoint _ _ _ _ _ _ (by omega),
      show (freePtr s).val + 32 + 32 = (freePtr s).val + 64 by omega, readBytes_copyState_dst]
    simp only [storeAt, allocState, ite_true, grow]
    rw [readBytes_writeWord, Evm.readBytes_writeWord_disjoint _ _ _ _ _ (by omega),
      Evm.readBytes_writeWord_disjoint _ _ _ _ _ (by omega), Evm.readBytes_writeWord_disjoint _ _ _ _ _ (by omega),
      holds.bytes]

/-- `concat(a, y)` adds `64 + len(y)` to the free pointer in word arithmetic. -/
theorem concatWordBytes_freePtr (a o : Word) (s : Evm.State) (low : 96 ≤ (freePtr s).val) :
    freePtr (concatWordBytesState a o s) =
      (freePtr s).add ((Word.ofNatModulo 64).add (Evm.readWord s.memory o.val)) := by
  have low' : 96 ≤ (Evm.readWord s.memory 64).val := low
  simp only [freePtr, concatWordBytesState]
  rw [readWord_copyState_disjoint _ _ _ _ _ (by omega)]
  simp only [storeAt, allocState, ite_true, grow, freePtr]
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
    Evm.readWord_writeWord]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `concat(a, b)` of two `bytes32`: the `memory<bytes>` at the old free pointer. -/
theorem concatWords_law (a b : Word) (h : Heap) (ok : (freePtr h.evm).val + 96 < wordModulus) :
    CallOutcome (applyFunction p ConcatWords.instantiation ConcatWords.evidence
      [nominalWord Sol.Std.std.bytes32.id a, nominalWord Sol.Std.std.bytes32.id b]) h
      (.ok (memBytes (freePtr h.evm))) (concatWordsState a b h.evm) := by
  have s64 : (Word.ofNatModulo 32 : Word).add (Word.ofNatModulo 32) = Word.ofNatModulo 64 := by decide
  have s96 : (Word.ofNatModulo 64 : Word).add (Word.ofNatModulo 32) = Word.ofNatModulo 96 := by decide
  have v96 : (Word.ofNatModulo 96 : Word).val = 96 := rfl
  have fits : AddFits (freePtr h.evm) (Word.ofNatModulo 96) := (addFits_iff _ _).mpr (by rw [v96]; omega)
  have t32 : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 := add_val _ 32 (by omega)
  have t64 : (((freePtr h.evm).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 64 := by
    rw [add_val _ 32 (by omega), t32]
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) (Word.ofNatModulo 64)
    ⟨cells, allocState true (Word.ofNatModulo 96) h.evm⟩ (by omega)
  have r32 : (freePtr h.evm).val + 32 + 32 ≤ wordModulus := by omega
  have r64 : (freePtr h.evm).val + 64 + 32 ≤ wordModulus := by omega
  have enc1 (h' : Heap) := memBytes32Encode_law ext a ((freePtr h.evm).add (Word.ofNatModulo 32)) h' (by rw [t32]; omega)
  have enc2 (h' : Heap) := memBytes32Encode_law ext b (((freePtr h.evm).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32)) h'
    (by rw [t64]; omega)
  solcore_run ConcatWords [s64, s96, fits, allocResult, t32, t64, r32, r64, concatWordsState]

/-- `concat(a, y)` of a `bytes32` and the `memory<bytes>` at `o`. -/
theorem concatWordBytes_law (a o : Word) (h : Heap) (low : 96 ≤ o.val)
    (below : o.val + 32 ≤ (freePtr h.evm).val)
    (ok : (freePtr h.evm).val + 64 + (Evm.readWord h.evm.memory o.val).val < wordModulus) :
    CallOutcome (applyFunction p ConcatWordBytes.instantiation ConcatWordBytes.evidence
      [nominalWord Sol.Std.std.bytes32.id a, memBytes o]) h
      (.ok (memBytes (freePtr h.evm))) (concatWordBytesState a o h.evm) := by
  have s64 : (Word.ofNatModulo 32 : Word).add (Word.ofNatModulo 32) = Word.ofNatModulo 64 := by decide
  have v64 : (Word.ofNatModulo 64 : Word).val = 64 := rfl
  have v32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  have size : ((Word.ofNatModulo 64 : Word).add (Evm.readWord h.evm.memory o.val)).val =
      64 + (Evm.readWord h.evm.memory o.val).val := by rw [cursor_add_val _ _ (by rw [v64]; omega), v64]
  have fits : AddFits (freePtr h.evm) ((Word.ofNatModulo 64).add (Evm.readWord h.evm.memory o.val)) :=
    (addFits_iff _ _).mpr (by rw [size]; omega)
  have fg : freePtr (grow h.evm (o.val + 32)) = freePtr h.evm := rfl
  have t32 : ((freePtr h.evm).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 32 := add_val _ 32 (by omega)
  have t64 : (((freePtr h.evm).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32)).val = (freePtr h.evm).val + 64 := by
    rw [add_val _ 32 (by omega), t32]
  have r0 : (freePtr h.evm).val + 32 ≤ wordModulus := by omega
  have r32 : (freePtr h.evm).val + 32 + 32 ≤ wordModulus := by omega
  have inside : o.val + 32 < wordModulus := by omega
  have o32 : o.val + 32 ≤ wordModulus := by omega
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) ((Word.ofNatModulo 32).add (Evm.readWord h.evm.memory o.val))
    ⟨cells, allocState true ((Word.ofNatModulo 64).add (Evm.readWord h.evm.memory o.val)) (grow h.evm (o.val + 32))⟩ r0
  have enc (h' : Heap) := memBytes32Encode_law ext a ((freePtr h.evm).add (Word.ofNatModulo 32)) h' (by rw [t32]; omega)
  have keep : Evm.readWord (storeAt (storeAt (allocState true ((Word.ofNatModulo 64).add (Evm.readWord h.evm.memory o.val))
      (grow h.evm (o.val + 32))) (freePtr h.evm).val ((Word.ofNatModulo 32).add (Evm.readWord h.evm.memory o.val)))
      ((freePtr h.evm).val + 32) a).memory o.val = Evm.readWord h.evm.memory o.val := by
    simp only [storeAt, allocState, ite_true, grow]
    rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), Evm.readWord_writeWord_disjoint _ _ _ _ (by omega),
      Evm.readWord_writeWord_disjoint _ _ _ _ (by omega)]
  have efits : max (((freePtr h.evm).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32)).val (o.val + 32) +
      (Evm.readWord h.evm.memory o.val).val ≤ wordModulus := by
    rw [t64]; simp only [Nat.max_def]; split <;> omega
  have copy (cells : List Cell) := memBytesEncode_law ext o (((freePtr h.evm).add (Word.ofNatModulo 32)).add (Word.ofNatModulo 32))
    ⟨cells, storeAt (storeAt (allocState true ((Word.ofNatModulo 64).add (Evm.readWord h.evm.memory o.val))
      (grow h.evm (o.val + 32))) (freePtr h.evm).val ((Word.ofNatModulo 32).add (Evm.readWord h.evm.memory o.val)))
      ((freePtr h.evm).val + 32) a⟩ inside (by simp only; rw [keep]; exact efits)
  simp only [keep, t64] at copy
  solcore_run ConcatWordBytes [s64, fits, fg, allocResult, t32, t64, r0, r32, inside, o32, keep, efits,
    concatWordBytesState]

/-- `keccak256_` of a `memory<bytes>` holding `bs` is the hash of `bs`. -/
theorem keccakBytes_bytesAt (o : Word) (bs : Evm.Bytes) (h : Heap) (holds : BytesAt h.evm.memory o.val bs)
    (fits : o.val + 32 + bs.length < wordModulus) :
    CallOutcome (applyFunction p KeccakBytes.instantiation KeccakBytes.evidence [memBytes o]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (Evm.hashBytes bs)))
      (grow (grow h.evm (o.val + 32)) (Evm.rangeEnd (o.val + 32) bs.length)) := by
  have len : (Word.ofNatModulo bs.length : Word).val = bs.length := Nat.mod_eq_of_lt (by omega)
  have keccak := keccak_bytes_law ext o h (by rw [holds.length, len]; exact fits)
  rw [holds.length, len, holds.bytes] at keccak
  exact keccak

end

end Solcore.Prove.StdLaws
