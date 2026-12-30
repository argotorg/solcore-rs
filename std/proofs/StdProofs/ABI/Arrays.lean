import StdProofs.ABI.Encoding
import StdProofs.ABI.Decoding
import StdProofs.ABI.Readers
import StdProofs.MemoryArrays
import Solcore.Prove.Tactic.Loop

/-! `memory<T[]>`'s ABI codecs: `Sol.Std.std.«impl#ABIEncode<memory(DynArray($0))>».encodeInto` and
`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(DynArray($1)),$0),memory(DynArray($2))>».decode`,
each a `for` loop over the elements, proved at `uint256` by the loops' own laws (`solcore_loop`).

The encoder writes the offset word and the length, then each element through `UintEnc`
(`UintArrayEnc.law`, a node with `run` and `fits` as `ABI/Encoding`'s); `encodeArray_words` says
what the encoding writes. The decoder allocates the array and sets each element to its calldata
word (`UintArrayDecode.law`, through `UintArrayDecodeLoop.law`); `decodeArrayState_holds` says the
array holds those words. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

/-! ## A memory array's words -/

/-- The words of the memory array at `ptr`: as many as its length word says, element `i` at
`ptr + 32 + 32 * i`. Under `HoldsWords mem ptr xs` they are `xs` (`HoldsWords.words_eq`). -/
def memoryWords (mem : Nat → Evm.Byte) (ptr : Word) : List Word :=
  List.ofFn fun i : Fin (Evm.readWord mem ptr.val).val => Evm.readWord mem (ptr.val + 32 + 32 * i.val)

theorem ofNatModulo_val {n : Nat} (lt : n < wordModulus) : (Word.ofNatModulo n).val = n := by
  simp only [Word.ofNatModulo]; exact Nat.mod_eq_of_lt lt

theorem HoldsWords.length_val {mem ptr xs} (holds : HoldsWords mem ptr xs) :
    (Evm.readWord mem ptr.val).val = xs.length := by
  have := holds.fits
  rw [holds.length]; exact ofNatModulo_val (by omega)

/-- An array known to hold `xs` has `xs` as its words. -/
theorem HoldsWords.words_eq {mem ptr xs} (holds : HoldsWords mem ptr xs) : memoryWords mem ptr = xs := by
  have len := holds.length_val
  apply List.ext_getElem
  · simp [memoryWords, len]
  · intro i _ lt
    simp only [memoryWords, List.getElem_ofFn]
    exact holds.elements i lt

/-- Every array that fits below `2^256` holds its words. -/
theorem HoldsWords.of_room {mem ptr} (room : ptr.val + 32 * (1 + (Evm.readWord mem ptr.val).val) ≤ wordModulus) :
    HoldsWords mem ptr (memoryWords mem ptr) := by
  refine ⟨?_, ?_, by simpa [memoryWords] using room⟩
  · simp only [memoryWords, List.length_ofFn]
    exact Fin.ext (ofNatModulo_val (Evm.readWord mem ptr.val).isLt).symm
  · intro i lt
    simp [memoryWords]

/-- Reading grows the active memory and leaves its bytes. -/
theorem HoldsWords.grow {s : Evm.State} {ptr xs} (holds : HoldsWords s.memory ptr xs) (n : Nat) :
    HoldsWords (grow s n).memory ptr xs := holds

/-- A word stored outside the array leaves it held. -/
theorem HoldsWords.storeAt_apart {s : Evm.State} {ptr xs} (holds : HoldsWords s.memory ptr xs) (a : Nat) (v : Word)
    (apart : a + 32 ≤ ptr.val ∨ ptr.val + 32 * (1 + xs.length) ≤ a) :
    HoldsWords (storeAt s a v).memory ptr xs := by
  refine ⟨?_, ?_, holds.fits⟩
  · show Evm.readWord (Evm.writeWord s.memory a v) ptr.val = _
    rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.length]
  · intro i lt
    show Evm.readWord (Evm.writeWord s.memory a v) _ = _
    rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.elements i lt]

/-- A word stored at element `i` replaces it. -/
theorem HoldsWords.storeAt_element {s : Evm.State} {ptr xs} (holds : HoldsWords s.memory ptr xs) (i : Nat)
    (lt : i < xs.length) (v : Word) :
    HoldsWords (storeAt s (ptr.val + 32 + 32 * i) v).memory ptr (xs.set i v) :=
  holds.write i lt v

/-- `IndexAccess.set` of each `x` of `xs` from element `i` on, into the array at `arr`. -/
def writeElements (arr : Word) : List Word → Nat → Evm.State → Evm.State
  | [], _, s => s
  | x :: xs, i, s => writeElements arr xs (i + 1) (storeAt (grow s (arr.val + 32)) (arr.val + 32 + 32 * i) x)

/-- Setting element `i` and keeping the first `i + 1`. -/
theorem take_set_succ (ys : List Word) (i : Nat) (x : Word) (lt : i < ys.length) :
    (ys.set i x).take (i + 1) = ys.take i ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    by_cases e : j = i
    · subst e
      have tk : (ys.take j).length = j := by simp; omega
      rw [List.getElem_append_right (by omega)]
      simp [tk]
    · have : j < i := by omega
      simp [List.getElem_append_left (by simp; omega : j < (ys.take i).length), List.getElem_set_ne (Ne.symm e)]

/-- The writes from element `i` on fill the array's elements `i, i + 1, …` with `xs`. -/
theorem writeElements_holds (arr : Word) :
    ∀ (xs : List Word) (i : Nat) (s : Evm.State) (ys : List Word),
      HoldsWords s.memory arr ys → i + xs.length = ys.length →
      HoldsWords (writeElements arr xs i s).memory arr (ys.take i ++ xs)
  | [], i, s, ys, holds, len => by
    simp only [writeElements, List.append_nil]
    rw [List.take_of_length_le (by simp at len; omega)]; exact holds
  | x :: xs, i, s, ys, holds, len => by
    simp only [List.length_cons] at len
    have lt : i < ys.length := by omega
    have next := writeElements_holds arr xs (i + 1) _ (ys.set i x)
      ((holds.grow (arr.val + 32)).storeAt_element i lt x) (by simp; omega)
    rw [take_set_succ ys i x lt, List.append_assoc] at next
    exact next

/-! ## Encode

`encodeInto` of an array writes the offset `tail - base` at its head and the length at `tail`,
then encodes element `i`, read from the source array, with its head at `tail + 32 + i * stride`,
threading the tail from `tail + 32 + len * stride`. -/

/-- An element encoder's run (an encode node's `run`): the new tail and the state after encoding
`x` with its head at `base + offset` and its tail from `tail`. -/
abbrev ElementRun := Word → Word → Word → Word → Evm.State → Word × Evm.State
/-- An element encoder's premise (an encode node's `fits`). -/
abbrev ElementFits := Word → Word → Word → Word → Evm.State → Prop

/-- The state `IndexAccess.get(arr, i)` leaves at the array `src`: the length word and element `i`
read, so the active memory grows over them. -/
def elementRead (src : Word) (i : Nat) (s : Evm.State) : Evm.State :=
  grow (grow s (src.val + 32)) (src.val + 32 + 32 * i + 32)

/-- The loop from element `i` on: each `x` of `xs` encoded by `run` with its head at
`elements + i * stride`, the tail threaded from `tail`. -/
def encodeElements (run : ElementRun) (src elements stride : Word) :
    List Word → Nat → Word → Evm.State → Word × Evm.State
  | [], _, tail, s => (tail, s)
  | x :: xs, i, tail, s =>
    let r := run x elements ((Word.ofNatModulo i).mul stride) tail (elementRead src i s)
    encodeElements run src elements stride xs (i + 1) r.1 r.2

/-- What each round needs: the source still holds `all` when element `i` is read, and the
element's encoder fits. -/
def encodeElementsFit (run : ElementRun) (fits : ElementFits) (all : List Word) (src elements stride : Word) :
    List Word → Nat → Word → Evm.State → Prop
  | [], _, _, _ => True
  | x :: xs, i, tail, s =>
    HoldsWords s.memory src all ∧
      fits x elements ((Word.ofNatModulo i).mul stride) tail (elementRead src i s) ∧
      let r := run x elements ((Word.ofNatModulo i).mul stride) tail (elementRead src i s)
      encodeElementsFit run fits all src elements stride xs (i + 1) r.1 r.2

/-- Before the loop the encoder reads the length, writes `tail - base` at the head, then writes
the length at `tail`. -/
def encodeArrayHead (src base off tail : Word) (n : Nat) (s : Evm.State) : Evm.State :=
  storeAt (storeAt (grow s (src.val + 32)) (base.add off).val (tail.sub base)) tail.val (Word.ofNatModulo n)

/-- `encodeInto(x, base, offset, tail)` of the array at `src` holding `xs`: the head writes, then
the elements from `tail + 32`, their own tail from `tail + 32 + len * stride`. -/
def encodeArray (run : ElementRun) (stride : Word) (xs : List Word) (src base off tail : Word)
    (s : Evm.State) : Word × Evm.State :=
  let elements := tail.add (Word.ofNatModulo 32)
  encodeElements run src elements stride xs 0 (elements.add ((Word.ofNatModulo xs.length).mul stride))
    (encodeArrayHead src base off tail xs.length s)

/-- When `encodeInto` of the array at `src` holding `xs` returns: the head writes land, and every
round fits. -/
structure EncodeArrayFits (run : ElementRun) (fits : ElementFits) (stride : Word) (xs : List Word)
    (src base off tail : Word) (s : Evm.State) : Prop where
  head : (base.add off).val + 32 ≤ wordModulus
  length : tail.val + 32 ≤ wordModulus
  rounds : encodeElementsFit run fits xs src (tail.add (Word.ofNatModulo 32)) stride xs 0
    ((tail.add (Word.ofNatModulo 32)).add ((Word.ofNatModulo xs.length).mul stride))
    (encodeArrayHead src base off tail xs.length s)

/-- A one-word element encoder (`solcore_abi_encode_word`'s `run`): `wire x` at the head. -/
def wordRun (wire : Word → Word) : ElementRun := fun x base off tail s => (tail, storeAt s (base.add off).val (wire x))
/-- Its premise: the head word lies below `2^256`. -/
def wordFits : ElementFits := fun _ base off _ _ => (base.add off).val + 32 ≤ wordModulus

local notation "w32" => Word.ofNatModulo 32

/-- The loop over one-word elements, from element `i` on, writes `wire x` for each `x` of `xs` at
the elements' words of the encoding at `tail`, and keeps the source array apart from it. -/
theorem encodeWords (wire : Word → Word) (src tail : Word) (all : List Word)
    (apart : src.val + 32 * (1 + all.length) ≤ tail.val ∨ tail.val + 32 * (1 + all.length) ≤ src.val) :
    ∀ (xs : List Word) (i : Nat) (t : Word) (s : Evm.State) (ys : List Word),
      i + xs.length = all.length → ys.length = all.length →
      HoldsWords s.memory src all → HoldsWords s.memory tail ys →
      encodeElementsFit (wordRun wire) wordFits all src (tail.add w32) w32 xs i t s ∧
      (encodeElements (wordRun wire) src (tail.add w32) w32 xs i t s).1 = t ∧
      HoldsWords (encodeElements (wordRun wire) src (tail.add w32) w32 xs i t s).2.memory tail
        (ys.take i ++ xs.map wire)
  | [], i, t, s, ys, len, ylen, _, out => by
    refine ⟨trivial, rfl, ?_⟩
    simp only [encodeElements, List.map_nil, List.append_nil]
    rw [List.take_of_length_le (by simp at len; omega)]; exact out
  | x :: xs, i, t, s, ys, len, ylen, src_, out => by
    simp only [List.length_cons] at len
    have fits := out.fits
    have afits := src_.fits
    have lt : i < ys.length := by omega
    have ival : (Word.ofNatModulo i).val = i := ofNatModulo_val (by omega)
    have addr : ((tail.add w32).add ((Word.ofNatModulo i).mul w32)).val = tail.val + 32 + 32 * i := by
      have e := elementAt_val tail (Word.ofNatModulo i) ys.length (by omega) fits
      rw [ival] at e; exact e
    have src' : HoldsWords (storeAt (elementRead src i s) (tail.val + 32 + 32 * i) (wire x)).memory src all :=
      ((src_.grow _).grow _).storeAt_apart _ _ (by omega)
    have out' := ((out.grow (src.val + 32)).grow (src.val + 32 + 32 * i + 32)).storeAt_element i lt (wire x)
    obtain ⟨f, r, h⟩ := encodeWords wire src tail all apart xs (i + 1) t _ (ys.set i (wire x)) (by omega)
      (by simp; omega) src' out'
    refine ⟨⟨src_, by show _ + 32 ≤ _; rw [addr]; omega, ?_⟩, ?_, ?_⟩
    · simp only [wordRun, addr]; exact f
    · simp only [encodeElements, wordRun, addr]; exact r
    · simp only [encodeElements, wordRun, addr, List.map_cons]
      rw [take_set_succ ys i _ lt, List.append_assoc] at h
      exact h

/-! ## Decode

`decode` reads the offset word at the head, the length at the tail, checks that the elements
lie inside calldata, allocates the array and sets each element to its decoded word. -/

/-- The array at head `ptr + off` in calldata: the offset word, the length word at `ptr + tail`,
the elements after it. -/
def arrayTailAt (ptr off : Word) (s : Evm.State) : Word := Evm.calldataload (ptr.add off) s
def arrayLengthAt (ptr off : Word) (s : Evm.State) : Word := Evm.calldataload (ptr.add (arrayTailAt ptr off s)) s
def arrayElementsAt (ptr off : Word) (s : Evm.State) : Word := (ptr.add (arrayTailAt ptr off s)).add (Word.ofNatModulo 32)

/-- `n` calldata words from `el`. -/
def calldataWordsAt (el : Word) (n : Nat) (s : Evm.State) : List Word :=
  List.ofFn fun i : Fin n => wordAt s (el.val + 32 * i.val)

/-- The words of the array's elements in calldata. -/
def calldataWords (ptr off : Word) (s : Evm.State) : List Word :=
  calldataWordsAt (arrayElementsAt ptr off s) (arrayLengthAt ptr off s).val s

/-- `decode`'s state: the array allocated at the free pointer with its length word, then each
element written. -/
def decodeArrayState (ptr off : Word) (s : Evm.State) : Evm.State :=
  writeElements (freePtr s) (calldataWords ptr off s) 0 (dynArrayState true true (arrayLengthAt ptr off s) s)

/-- When the decode returns: the head, the length word and the elements inside calldata, the
length below `arrayLimit`, and the allocation without wrap. -/
structure DecodeArrayFits (ptr off : Word) (s : Evm.State) : Prop where
  head : ptr.val + off.val + 32 ≤ (Evm.calldatasize s).val
  body : ptr.val + (arrayTailAt ptr off s).val + 32 + 32 * (arrayLengthAt ptr off s).val ≤ (Evm.calldatasize s).val
  length : arrayLengthAt ptr off s < arrayLimit
  alloc : AddFits (freePtr s) (arraySize (arrayLengthAt ptr off s))

/-- The decoded array holds the calldata's element words. -/
theorem decodeArrayState_holds (ptr off : Word) (s : Evm.State) (ok : DecodeArrayFits ptr off s) :
    HoldsWords (decodeArrayState ptr off s).memory (freePtr s) (calldataWords ptr off s) := by
  have size := arraySize_val _ ok.length
  have room := (addFits_iff _ _).mp ok.alloc
  have len : Evm.readWord (dynArrayState true true (arrayLengthAt ptr off s) s).memory (freePtr s).val =
      arrayLengthAt ptr off s := by
    simp [dynArrayState, storeAt]
  have held := HoldsWords.of_room (mem := (dynArrayState true true (arrayLengthAt ptr off s) s).memory)
    (ptr := freePtr s) (by rw [len]; omega)
  have := writeElements_holds (freePtr s) (calldataWords ptr off s) 0 _ _ held
    (by simp [memoryWords, len, calldataWords, calldataWordsAt])
  simpa [decodeArrayState] using this

/-- The offset write at the head precedes the array writes at `tail`. The array holds its length
word followed by each element's wire word. -/
theorem encodeArray_words (wire : Word → Word) (xs : List Word) (src base off tail : Word) (s : Evm.State)
    (holds : HoldsWords s.memory src xs)
    (head : (base.add off).val + 32 ≤ wordModulus)
    (room : tail.val + 32 * (1 + xs.length) < wordModulus)
    (apart : src.val + 32 * (1 + xs.length) ≤ tail.val ∨ tail.val + 32 * (1 + xs.length) ≤ src.val)
    (headApart : (base.add off).val + 32 ≤ src.val ∨ src.val + 32 * (1 + xs.length) ≤ (base.add off).val) :
    EncodeArrayFits (wordRun wire) wordFits w32 xs src base off tail s ∧
      (encodeArray (wordRun wire) w32 xs src base off tail s).1.val = tail.val + 32 * (1 + xs.length) ∧
      HoldsWords (encodeArray (wordRun wire) w32 xs src base off tail s).2.memory tail (xs.map wire) := by
  have sfits := holds.fits
  have src0 : HoldsWords (encodeArrayHead src base off tail xs.length s).memory src xs :=
    (((holds.grow _).storeAt_apart _ _ headApart).storeAt_apart _ _ (by omega))
  have len : Evm.readWord (encodeArrayHead src base off tail xs.length s).memory tail.val =
      Word.ofNatModulo xs.length := by simp [encodeArrayHead, storeAt]
  have lval : (Word.ofNatModulo xs.length).val = xs.length := ofNatModulo_val (by omega)
  have out0 := HoldsWords.of_room (mem := (encodeArrayHead src base off tail xs.length s).memory) (ptr := tail)
    (by rw [len, lval]; omega)
  obtain ⟨f, r, h⟩ := encodeWords wire src tail xs apart xs 0
    ((tail.add w32).add ((Word.ofNatModulo xs.length).mul w32)) _ _ (by omega)
    (by simp [memoryWords, len, lval]) src0 out0
  refine ⟨⟨head, by omega, f⟩, ?_, h⟩
  simp only [encodeArray]; rw [r]
  have mul : ((Word.ofNatModulo xs.length).mul w32).val = 32 * xs.length := by
    show ((Word.ofNatModulo xs.length).val * ((32 : Nat) % wordModulus)) % wordModulus = _
    rw [lval, Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]; omega
  have add : (tail.add w32).val = tail.val + 32 := by
    show (tail.val + (32 : Nat) % wordModulus) % wordModulus = _
    rw [Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]
  show ((tail.add w32).val + ((Word.ofNatModulo xs.length).mul w32).val) % wordModulus = _
  rw [mul, add, Nat.mod_eq_of_lt (by omega)]; omega


/-! ## At `memory<uint256[]>`

The prepared bodies at `uint256` and their loops. The loops' laws start from any frame cells with
the locals at their indices; the body laws run up to the loop, rewrite it by its law and run on
(the decoder first replaces its callees' fresh cells by variables, `solcore_generalize_fresh`). -/

open Tactic (implEvidence evidenceDictionary nominalWord storageRef)
solcore_prepare
  Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(DynArray($1)),$0),memory(DynArray($2))>».decode.definition
  as UintArrayDecode at [calldataReaderTy, uintTy, uintTy]
  with evidenceDictionary [UintAttribs.member, memTypedefUint, readerMember, UintDecode.member]
solcore_loop UintArrayDecode as UintArrayDecodeLoop
solcore_abi_get_reader (memArrayTy uintTy) as UintArrayGetReader
open Tactic (bound_of_at getElem_of_at set_at read_set write_set written length_written read_written write_written
  getElem?_written_cons getElem_written_cons updateAt_cons updateAt_nil)

/-- A frame's `word` local. -/
private abbrev wordCell (x : Word) : Cell := ⟨.word, some (.word x), none⟩
set_option quotPrecheck false in
local notation "decTy" => ((TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.ABIDecoder.id)).application uintTy).application calldataReaderTy
set_option quotPrecheck false in
local notation "arrTy" => (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)).application ((TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.DynArray.id)).application uintTy)

/-- Word arithmetic of the loops' indices. -/
theorem mul32_val (n : Word) (lt : 32 * n.val < wordModulus) : (n.mul w32).val = 32 * n.val := by
  show (n.val * ((32 : Nat) % wordModulus)) % wordModulus = _
  rw [Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]; omega

theorem succ_val (i : Word) (lt : i.val + 1 < wordModulus) : (i.add (Word.ofNatModulo 1)).val = i.val + 1 := by
  simp only [Word.add, Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt lt]

/-- A local the loop's body declares sits after the frame's cells: its read skips them. -/
theorem read_after_set (cells tail : List Cell) (s : Evm.State) (j n : Nat) (c : Cell) :
    readCell? ⟨cells.set j c ++ tail, s⟩ ⟨cells.length + n⟩ = tail[n]? := by
  simp only [readCell?]
  rw [List.getElem?_append_right (by simp), List.length_set, Nat.add_sub_cancel_left]

/-- A local a loop's body declares, after the frame's written cells: its read skips them. -/
theorem read_after_written (cells tail : List Cell) (writes : List (Nat × Cell)) (s : Evm.State) (n : Nat) :
    readCell? ⟨written cells writes ++ tail, s⟩ ⟨cells.length + n⟩ = tail[n]? := by
  simp only [readCell?]
  rw [List.getElem?_append_right (by simp), length_written, Nat.add_sub_cancel_left]

/-- Calldata words depend only on the call. -/
theorem wordAt_of_call {s t : Evm.State} (same : t.call = s.call) (n : Nat) : wordAt t n = wordAt s n := by
  simp only [wordAt, Evm.calldataload, same]

private theorem call_storeAt (s : Evm.State) (o : Nat) (v : Word) : (storeAt s o v).call = s.call := rfl
private theorem call_grow (s : Evm.State) (n : Nat) : (grow s n).call = s.call := rfl
private theorem call_panicState (code : Word) (s : Evm.State) : (panicState code s).call = s.call := rfl

/-- The allocation keeps the call, so its calldata. -/
theorem call_dynArrayState (short fits : Bool) (n : Word) (s : Evm.State) :
    (dynArrayState short fits n s).call = s.call := by
  unfold dynArrayState
  split
  · split
    · rw [call_storeAt]; unfold allocState; rw [ite_eq_left rfl, call_storeAt, call_grow]
    · rw [call_panicState, call_grow]
  · rw [call_panicState]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- From cells holding the length, the stride `32`, the result array at `arr` and the element
decoder at `el`, with `i = 0`, the loop sets element `i` of the array to calldata word
`el + 32 * i` for each `i < len`, and leaves `i = len`. -/
theorem UintArrayDecodeLoop.law (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ : Nat)
    (el arr len : Word)
    (atLen : cells[l₅]? = some (wordCell len)) (atStride : cells[l₇]? = some (wordCell w32))
    (atResult : cells[l₈]? = some ⟨arrTy, some (memArray uintTy arr), none⟩)
    (atDec : cells[l₉]? = some ⟨decTy, some (decoderValue uintTy el), none⟩)
    (atI : cells[l₁₀]? = some (wordCell Word.zero))
    (ne₅ : l₁₀ ≠ l₅) (ne₇ : l₁₀ ≠ l₇) (ne₈ : l₁₀ ≠ l₈) (ne₉ : l₁₀ ≠ l₉)
    (lenAt : Evm.readWord s.memory arr.val = len) (room : arr.val + 32 * (1 + len.val) ≤ wordModulus)
    (bound : el.val + 32 * len.val ≤ (Evm.calldatasize s).val) :
    LoopOutcome (UintArrayDecodeLoop.run p (UintArrayDecodeLoop.env l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀)) ⟨cells, s⟩
      (cells.set l₁₀ (wordCell len))
      (.ok (UintArrayDecodeLoop.context p, .fallthrough (UintArrayDecodeLoop.env l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀)))
      (writeElements arr (calldataWordsAt el len.val s) 0 s) := by
  have holds := HoldsWords.of_room (mem := s.memory) (ptr := arr) (by rw [lenAt]; exact room)
  have ylen : (memoryWords s.memory arr).length = len.val := by simp [memoryWords, lenAt]
  have b₅ := bound_of_at atLen
  have b₇ := bound_of_at atStride
  have b₈ := bound_of_at atResult
  have b₉ := bound_of_at atDec
  have b₁₀ := bound_of_at atI
  have g₅ := getElem_of_at atLen
  have g₇ := getElem_of_at atStride
  have g₈ := getElem_of_at atResult
  have g₉ := getElem_of_at atDec
  have afits := holds.fits
  have size := (Evm.calldatasize s).isLt
  apply loopOutcome_of_append (by simp)
  refine evalLoop_induction (cells.set l₁₀ (wordCell len)) (writeElements arr (calldataWordsAt el len.val s) 0 s)
    (fun k h => ∃ (i : Word) (tail : List Cell) (t : Evm.State) (zs : List Word), i.val + k = len.val ∧
      h = ⟨cells.set l₁₀ (wordCell i) ++ tail, t⟩ ∧ t.call = s.call ∧ HoldsWords t.memory arr zs ∧
      zs.length = len.val ∧
      writeElements arr ((calldataWordsAt el len.val s).drop i.val) i.val t =
        writeElements arr (calldataWordsAt el len.val s) 0 s)
    ?round ?exit len.val _
    ⟨Word.zero, [], s, memoryWords s.memory arr, by change 0 + len.val = _; omega, by rw [List.append_nil, set_at atI], rfl, holds, ylen, rfl⟩
  case round =>
    rintro k _ ⟨i, tail, t, zs, ib, rfl, call, held, zlen, target⟩ again
    have less : i < len := by change i.val < len.val; omega
    have next : (i.add (Word.ofNatModulo 1)).val + k = len.val := by rw [succ_val i (by omega)]; omega
    have mul := mul32_val i (by omega)
    have inside : i < Evm.readWord t.memory arr.val := by
      rw [held.length]; change i.val < (Word.ofNatModulo zs.length).val
      rw [ofNatModulo_val (by have := held.fits; omega)]; omega
    have room := held.room
    have cds : Evm.calldatasize t = Evm.calldatasize s := by simp only [Evm.calldatasize, call]
    have dec (c : List Cell) := UintDecode.law ext el (i.mul w32) ⟨c, t⟩
      (by show _ ≤ (Evm.calldatasize t).val; rw [cds, mul]; omega)
    have st (c : List Cell) := MemSetUint.law ext arr i (wordAt t (el.val + (i.mul w32).val)) ⟨c, t⟩ room
    simp only [mul, wordAt_of_call call, inside, decide_true, indexResult, indexState, ite_true] at dec st
    have x : (calldataWordsAt el len.val s).drop i.val =
        wordAt s (el.val + 32 * i.val) :: (calldataWordsAt el len.val s).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [calldataWordsAt]; omega)]
      simp [calldataWordsAt]
    rw [x] at target
    refine ⟨_, ?_, i.add (Word.ofNatModulo 1), ?_,
      storeAt (grow t (arr.val + 32)) (arr.val + 32 + 32 * i.val) (wordAt s (el.val + 32 * i.val)),
      zs.set i.val (wordAt s (el.val + 32 * i.val)),
      next, rfl, call, held.write i.val (by omega) _, by simp [zlen], ?_⟩
    · solcore_step UintArrayDecode in p [less, wordCell, read_set, write_set, read_after_set, List.getElem?_set_ne,
        List.getElem?_set_self, List.set_set, atLen, atStride, atResult, atDec, g₅, g₇, g₈, g₉, dec, st,
        uint_constructed]
    all_goals (rw [succ_val i (by omega)]; exact target)
  case exit =>
    rintro _ ⟨i, tail, t, zs, ib, rfl, call, held, zlen, target⟩ again
    have done_ : ¬ i < len := by change ¬ i.val < len.val; omega
    obtain rfl : i = len := Fin.ext (by omega)
    rw [List.drop_of_length_le (by simp [calldataWordsAt])] at target
    rw [← target]
    solcore_step UintArrayDecode in p [writeElements, done_, wordCell, read_set, List.getElem?_set_ne,
      List.getElem?_set_self, atLen, atStride, atResult, atDec, g₅, g₇, g₈, g₉]

/-- `decode` of `memory<uint256[]>` from calldata: the array at the old free pointer, holding the
calldata's element words (`decodeArrayState_holds`). -/
@[solcore_law] theorem UintArrayDecode.law (ptr off : Word) (h : Heap) (ok : DecodeArrayFits ptr off h.evm) :
    CallOutcome (invokeBody p (UintArrayDecode.body p) UintArrayDecode.evidence
      [decoderValue (memArrayTy uintTy) ptr, .word off]) h
      (.ok (memArray uintTy (freePtr h.evm))) (decodeArrayState ptr off h.evm) := by
  obtain ⟨hd, bd, ln, al⟩ := ok
  simp only [arrayTailAt, arrayLengthAt] at hd bd ln al
  have size := (Evm.calldatasize h.evm).isLt
  have v32 : (Word.ofNatModulo 32).val = 32 := rfl
  have offAt : (ptr.add off).val = ptr.val + off.val := cursor_add_val _ _ (by omega)
  have tailAt : (ptr.add (Evm.calldataload (ptr.add off) h.evm)).val =
      ptr.val + (Evm.calldataload (ptr.add off) h.evm).val := cursor_add_val _ _ (by omega)
  have elAt : ((ptr.add (Evm.calldataload (ptr.add off) h.evm)).add (Word.ofNatModulo 32)).val =
      ptr.val + (Evm.calldataload (ptr.add off) h.evm).val + 32 := by
    rw [cursor_add_val _ _ (by rw [tailAt, v32]; omega), tailAt, v32]
  have lnv : (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm).val <
      (wordModulus - 1) / 32 := ln
  have lenMul := mul32_val (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) (by omega)
  have b1 : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val := by omega
  have b2 : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val := by omega
  have b3 : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val := by omega
  have b4 : (ptr.add (Evm.calldataload (ptr.add off) h.evm)).val + 32 ≤ (Evm.calldatasize h.evm).val := by omega
  have b5 : (ptr.add (Evm.calldataload (ptr.add off) h.evm)).val + (Word.ofNatModulo 32).val ≤
      (Evm.calldatasize h.evm).val := by rw [v32]; omega
  have b6 : ((ptr.add (Evm.calldataload (ptr.add off) h.evm)).add (Word.ofNatModulo 32)).val +
      ((Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm).mul (Word.ofNatModulo 32)).val ≤
      (Evm.calldatasize h.evm).val := by rw [elAt, lenMul]; omega
  have size' := arraySize_val _ ln
  have roomF := (addFits_iff _ _).mp al
  have rd (cells : List Cell) := UintArrayGetReader.law ext ptr ⟨cells, h.evm⟩
  have a1 (cells : List Cell) := reader_advance ext ptr off ⟨cells, h.evm⟩ b1
  have r1 (cells : List Cell) := reader_read ext (ptr.add off) ⟨cells, h.evm⟩ b2
  have a2 (cells : List Cell) := reader_advance ext ptr (Evm.calldataload (ptr.add off) h.evm) ⟨cells, h.evm⟩ b3
  have r2 (cells : List Cell) := reader_read ext (ptr.add (Evm.calldataload (ptr.add off) h.evm)) ⟨cells, h.evm⟩ b4
  have a3 (cells : List Cell) := reader_advance ext (ptr.add (Evm.calldataload (ptr.add off) h.evm))
    (Word.ofNatModulo 32) ⟨cells, h.evm⟩ b5
  have chk (cells : List Cell) := checkArrayHead_law ext
    ((ptr.add (Evm.calldataload (ptr.add off) h.evm)).add (Word.ofNatModulo 32))
    (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) (Word.ofNatModulo 32)
    ⟨cells, h.evm⟩ (Or.inr (Fin.le_of_lt ln)) b6
  simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil, id]
      at rd
  simp only [memArrayTy, decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons,
    List.foldl_nil]
  have lnA := ln
  simp only [arrayLimit] at ln
  have lenAt : Evm.readWord (dynArrayState true true
      (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) h.evm).memory (freePtr h.evm).val =
      Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm := by
    simp [dynArrayState, storeAt]
  have callD : (dynArrayState true true
      (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) h.evm).call = h.evm.call :=
    call_dynArrayState _ _ _ _
  have roomA : (freePtr h.evm).val + 32 * (1 + (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm).val)
      ≤ wordModulus := by omega
  have boundA : ((ptr.add (Evm.calldataload (ptr.add off) h.evm)).add (Word.ofNatModulo 32)).val +
      32 * (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm).val ≤
      (Evm.calldatasize (dynArrayState true true
        (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) h.evm)).val := by
    have : Evm.calldatasize (dynArrayState true true
        (Evm.calldataload (ptr.add (Evm.calldataload (ptr.add off) h.evm)) h.evm) h.evm) = Evm.calldatasize h.evm := by
      simp only [Evm.calldatasize, callD]
    rw [this, elAt]; omega
  solcore_run UintArrayDecode [ln, lnA, al, guardedResult, guardedState, arrayResult]
  solcore_generalize_fresh
  rw [UintArrayDecodeLoop.law ext (lenAt := lenAt) (room := roomA) (bound := boundA)]
  · solcore_step UintArrayDecode in p [List.set, decodeArrayState, calldataWords, calldataWordsAt, arrayElementsAt,
      arrayLengthAt, arrayTailAt, wordAt_of_call callD]
  solcore_frame_facts
  all_goals exact ⟨rfl, rfl⟩
end

solcore_prepare Sol.Std.std.«impl#ABIEncode<memory(DynArray($0))>».encodeInto.definition as UintArrayEnc
  at [uintTy] with evidenceDictionary [memTypedefUint, UintEnc.attrs, UintEnc.member]
solcore_loop UintArrayEnc as UintArrayEncLoop

/-- A word is its value modulo `2^256`. -/
theorem ofNatModulo_self (w : Word) : Word.ofNatModulo w.val = w := Fin.ext (ofNatModulo_val w.isLt)

/-- `HoldsWords.inside` and `HoldsWords.elements` at a word index. -/
theorem HoldsWords.inside' {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Word) (lt : i.val < xs.length) :
    i < Evm.readWord mem ptr.val := by
  have := holds.inside i.val lt
  rwa [ofNatModulo_self] at this

theorem HoldsWords.read' {mem ptr xs} (holds : HoldsWords mem ptr xs) (i : Word) (lt : i.val < xs.length) :
    Evm.readWord mem (ptr.val + 32 + 32 * i.val) = xs[i.val] := holds.elements i.val lt

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- From cells holding the source array `src` with `xs`, its length, the elements' start `el`, the
stride `32`, the tail `t₀` and `i = 0`, the loop encodes each element and leaves the tail at `t₀`
and `i = len`. -/
theorem UintArrayEncLoop.law (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : Nat)
    (src el t₀ : Word) (xs : List Word)
    (atX : cells[l₀]? = some ⟨arrTy, some (memArray uintTy src), none⟩)
    (atLen : cells[l₅]? = some (wordCell (Word.ofNatModulo xs.length)))
    (atEl : cells[l₆]? = some (wordCell el)) (atStride : cells[l₇]? = some (wordCell w32))
    (atTail : cells[l₈]? = some (wordCell t₀)) (atI : cells[l₉]? = some (wordCell Word.zero))
    (ne₀ : l₉ ≠ l₀) (ne₅ : l₉ ≠ l₅) (ne₆ : l₉ ≠ l₆) (ne₇ : l₉ ≠ l₇) (ne₈ : l₉ ≠ l₈)
    (te₀ : l₈ ≠ l₀) (te₅ : l₈ ≠ l₅) (te₆ : l₈ ≠ l₆) (te₇ : l₈ ≠ l₇)
    (short : xs.length < wordModulus)
    (rounds : encodeElementsFit UintEnc.run UintEnc.fits xs src el w32 xs 0 t₀ s) :
    LoopOutcome (UintArrayEncLoop.run p (UintArrayEncLoop.env l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)) ⟨cells, s⟩
      (written cells [(l₉, wordCell (Word.ofNatModulo xs.length)),
        (l₈, wordCell (encodeElements UintEnc.run src el w32 xs 0 t₀ s).1)])
      (.ok (UintArrayEncLoop.context p, .fallthrough (UintArrayEncLoop.env l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉)))
      (encodeElements UintEnc.run src el w32 xs 0 t₀ s).2 := by
  have b₀ := bound_of_at atX
  have b₅ := bound_of_at atLen
  have b₆ := bound_of_at atEl
  have b₇ := bound_of_at atStride
  have b₈ := bound_of_at atTail
  have b₉ := bound_of_at atI
  have g₀ := getElem_of_at atX
  have g₅ := getElem_of_at atLen
  have g₆ := getElem_of_at atEl
  have g₇ := getElem_of_at atStride
  have nval : (Word.ofNatModulo xs.length).val = xs.length := ofNatModulo_val short
  apply loopOutcome_of_append (by simp)
  refine evalLoop_induction _ _
    (fun k h => ∃ (i t : Word) (tail : List Cell) (st : Evm.State), i.val + k = xs.length ∧
      h = ⟨written cells [(l₉, wordCell i), (l₈, wordCell t)] ++ tail, st⟩ ∧
      encodeElementsFit UintEnc.run UintEnc.fits xs src el w32 (xs.drop i.val) i.val t st ∧
      encodeElements UintEnc.run src el w32 (xs.drop i.val) i.val t st = encodeElements UintEnc.run src el w32 xs 0 t₀ s)
    ?round ?exit xs.length _
    ⟨Word.zero, t₀, [], s, by change 0 + _ = _; omega, by rw [List.append_nil]; simp only [written, set_at atTail, set_at atI], rounds, rfl⟩
  case round =>
    rintro k _ ⟨i, t, tail, st, ib, rfl, fit, target⟩ again
    have lt : i.val < xs.length := by omega
    have less : i < Word.ofNatModulo xs.length := by change i.val < _; rw [nval]; exact lt
    have next : (i.add (Word.ofNatModulo 1)).val + k = xs.length := by rw [succ_val i (by omega)]; omega
    rw [List.drop_eq_getElem_cons lt] at fit target
    obtain ⟨held, efit, rest⟩ := fit
    simp only [encodeElements] at target
    simp only [ofNatModulo_self] at efit rest target
    have inside : i < Evm.readWord st.memory src.val := held.inside' i lt
    have get (c : List Cell) := MemGetUint.law ext src i ⟨c, st⟩ held.room
    have enc (c : List Cell) := UintEnc.law ext xs[i.val] el (i.mul w32) t ⟨c, elementRead src i.val st⟩ efit
    simp only [inside, decide_true, indexResult, indexState, ite_true, held.read' i lt] at get
    simp only [elementRead] at enc
    refine ⟨_, ?_, i.add (Word.ofNatModulo 1), (UintEnc.run xs[i.val] el (i.mul w32) t (elementRead src i.val st)).1,
      ?_, (UintEnc.run xs[i.val] el (i.mul w32) t (elementRead src i.val st)).2, next, rfl, ?_, ?_⟩
    · solcore_step UintArrayEnc in p [less, wordCell, elementRead, read_written, write_written, read_after_written,
        getElem?_written_cons, getElem_written_cons, updateAt_cons, updateAt_nil, ne₀, ne₅, ne₆, ne₇, ne₈, te₀, te₅,
        te₆, te₇, Ne.symm ne₈, atX, atLen, atEl, atStride, g₀, g₅, g₆, g₇, get, enc, uint_constructed]
    · rw [succ_val i (by omega)]; exact rest
    · rw [succ_val i (by omega)]; exact target
  case exit =>
    rintro _ ⟨i, t, tail, st, ib, rfl, fit, target⟩ again
    have done_ : ¬ i < Word.ofNatModulo xs.length := by change ¬ i.val < _; rw [nval]; omega
    obtain rfl : i = Word.ofNatModulo xs.length := Fin.ext (by rw [nval]; omega)
    rw [nval, List.drop_of_length_le (Nat.le_refl _)] at target
    rw [← target]
    solcore_step UintArrayEnc in p [encodeElements, done_, wordCell, read_written, getElem?_written_cons,
      ne₀, ne₅, ne₆, ne₇, ne₈, te₀, te₅, te₆, te₇, atX, atLen, atEl, atStride, g₀, g₅, g₆, g₇]
end

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext
/-- `encodeInto` of `memory<uint256[]>` at an array known to hold `xs`. -/
theorem UintArrayEnc.holds (src base off tail : Word) (xs : List Word) (h : Heap) (holds : HoldsWords h.evm.memory src xs)
    (fits : EncodeArrayFits UintEnc.run UintEnc.fits UintEnc.width xs src base off tail h.evm) :
    CallOutcome (invokeBody p (UintArrayEnc.body p) UintArrayEnc.evidence
      [memArray uintTy src, .word base, .word off, .word tail]) h
      (.ok (.word (encodeArray UintEnc.run UintEnc.width xs src base off tail h.evm).1))
      (encodeArray UintEnc.run UintEnc.width xs src base off tail h.evm).2 := by
  obtain ⟨head, length, rounds⟩ := fits
  have sfits := holds.fits
  have ld (c : List Cell) := mload_law ext src ⟨c, h.evm⟩ (by omega)
  have st1 (c : List Cell) := mstore_law ext (base.add off) (tail.sub base) ⟨c, grow h.evm (src.val + 32)⟩ head
  have st2 (c : List Cell) := mstore_law ext tail (Word.ofNatModulo xs.length)
    ⟨c, storeAt (grow h.evm (src.val + 32)) (base.add off).val (tail.sub base)⟩ length
  have hl := holds.length
  solcore_run UintArrayEnc [hl]
  rw [UintArrayEncLoop.law ext]
  case rounds => exact rounds
  case short => omega
  · solcore_step UintArrayEnc in p [List.set, written, encodeArray, encodeArrayHead, UintEnc.width]
  solcore_frame_facts
end

/-! ### The encode node -/

abbrev UintArrayEnc.Val : Type := Word
noncomputable abbrev UintArrayEnc.value : Word → Value := memArray uintTy
/-- The node's run: the array's words as memory holds them, encoded at `tail`. -/
def UintArrayEnc.run (x base off tail : Word) (s : Evm.State) : Word × Evm.State :=
  encodeArray UintEnc.run UintEnc.width (memoryWords s.memory x) x base off tail s
/-- The node's premise: the array fits below `2^256`, and the encoding's writes land. -/
def UintArrayEnc.fits (x base off tail : Word) (s : Evm.State) : Prop :=
  x.val + 32 * (1 + (Evm.readWord s.memory x.val).val) ≤ wordModulus ∧
    EncodeArrayFits UintEnc.run UintEnc.fits UintEnc.width (memoryWords s.memory x) x base off tail s

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `encodeInto` of `memory<uint256[]>`, the node's law. -/
@[solcore_law] theorem UintArrayEnc.law (x base off tail : Word) (h : Heap)
    (fits : UintArrayEnc.fits x base off tail h.evm) :
    CallOutcome (invokeBody p (UintArrayEnc.body p) UintArrayEnc.evidence
      [UintArrayEnc.value x, .word base, .word off, .word tail]) h
      (.ok (.word (UintArrayEnc.run x base off tail h.evm).1)) (UintArrayEnc.run x base off tail h.evm).2 :=
  UintArrayEnc.holds ext x base off tail _ h (HoldsWords.of_room fits.1) fits.2
end

end Solcore.Prove.StdLaws
