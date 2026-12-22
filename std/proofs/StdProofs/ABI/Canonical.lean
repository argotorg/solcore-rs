import StdProofs.ABI.Decoding
import StdProofs.ABIGeneric

/-! Arguments on the wire in their canonical ABI encoding, and what the decode nodes do with them.

`Arg` is an argument by its decoder: one-word leaves, bytes-like values, pairs (consecutive fields
of one field list), dynamic tuples (an offset word in the head, the field list in the tail) and
`TupleValue`s. `Arg.encode` is the canonical encoding of a field list: its heads, then its tails, each
offset counted from the list's start; a bytes-like tail is its length word and its bytes padded to a
whole word (`padded`). `canonicalCall sel a` is the selector, then `a.encode`.

`Canon read fits a` states that a decode node (`ABI/Decode`) decodes `a` from its canonical layout:
it fits, returns `a.value` at the free pointer, and leaves `a.Post`: the call kept, the free pointer
moved past the decoded bytes-like values, memory below the old free pointer kept but for the free
pointer's word, and each bytes-like value held in memory (`HoldsBytes`). `canon_uint`,
`canon_address`, `canon_bytesLike`, `canon_pair`, `canon_tuple` and `canon_wrap` give it for std's
nodes, by their reads; `canon_call` at `abi_decode`'s reader, byte four. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

theorem readBytes_writeBytes_inner (m : Nat → Evm.Byte) (o i n : Nat) (bytes : Evm.Bytes)
    (inside : i + n ≤ bytes.length) :
    Evm.readBytes (Evm.writeBytes m o bytes) (o + i) n = (bytes.drop i).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [Evm.readBytes, List.getElem_map, List.getElem_range, Evm.writeBytes, List.getElem_take,
      List.getElem_drop]
    simp at h1
    rw [dite_eq_left (by omega)]
    congr 1; omega

theorem land_mask (n : Nat) (h : n < 2^256) : n &&& (2^256 - 1 - 31) = n / 32 * 32 := by
  have m : 2^256 - 1 - 31 = (2^251 - 1) <<< 5 := by rw [Nat.shiftLeft_eq]
  have d : n / 32 * 32 = (n >>> 5) <<< 5 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [m, d]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases five : 5 ≤ i
  · simp only [five, decide_true, Bool.true_and]
    by_cases top : i - 5 < 251
    · simp [top, Nat.add_sub_cancel' five]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [top, Nat.add_sub_cancel' five, this]
  · simp [five]

theorem roundUp32_val (v : Word) (fits : v.val + 31 < wordModulus) :
    (roundUp32 v).val = (v.val + 31) / 32 * 32 := by
  have w31 : (Word.ofNatModulo 31).val = 31 := rfl
  have sum : (v.add (Word.ofNatModulo 31)).val = v.val + 31 := by
    show (v.val + (Word.ofNatModulo 31).val) % wordModulus = _
    rw [w31]; exact Nat.mod_eq_of_lt fits
  show ((v.add (Word.ofNatModulo 31)).val &&& ((Word.ofNatModulo 31).bitNot).val) % wordModulus = _
  have mask : ((Word.ofNatModulo 31).bitNot).val = 2^256 - 1 - 31 := rfl
  rw [sum, mask, land_mask _ fits]
  exact Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self (v.val + 31) 32; omega)

theorem wordVal {n : Nat} (lt : n < wordModulus) : (Word.ofNatModulo n).val = n := by
  simp only [Word.ofNatModulo]; exact Nat.mod_eq_of_lt lt

/-- A bytes-like value on the wire: its length word, its bytes, zeros to a whole word. -/
def padded (bs : Evm.Bytes) : Evm.Bytes :=
  Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs ++ List.replicate (32 * Evm.StringMemory.slots bs - bs.length) 0

theorem padded_length (bs : Evm.Bytes) : (padded bs).length = 32 + 32 * Evm.StringMemory.slots bs := by
  simp only [padded, List.length_append, Evm.wordBytes_length, List.length_replicate, Evm.StringMemory.slots]
  omega

/-- `bs` occurs in `cd` at byte `i`. -/
def Occurs (cd : Evm.Bytes) (i : Nat) (bs : Evm.Bytes) : Prop :=
  ∃ pre post, cd = pre ++ (bs ++ post) ∧ pre.length = i

theorem Occurs.left {cd : Evm.Bytes} {i : Nat} {x y : Evm.Bytes} (o : Occurs cd i (x ++ y)) : Occurs cd i x :=
  let ⟨pre, post, e, l⟩ := o
  ⟨pre, y ++ post, by simp [e], l⟩

theorem Occurs.right {cd : Evm.Bytes} {i : Nat} {x y : Evm.Bytes} (o : Occurs cd i (x ++ y)) :
    Occurs cd (i + x.length) y :=
  let ⟨pre, post, e, l⟩ := o
  ⟨pre ++ x, post, by simp [e], by simp [l]⟩

theorem Occurs.bound {cd : Evm.Bytes} {i : Nat} {x : Evm.Bytes} (o : Occurs cd i x) : i + x.length ≤ cd.length := by
  obtain ⟨pre, post, e, l⟩ := o
  subst e; simp; omega

theorem Occurs.slice {cd : Evm.Bytes} {i : Nat} {x : Evm.Bytes} (o : Occurs cd i x) :
    ((cd.drop i).take x.length).rightpad x.length 0 = x := by
  obtain ⟨pre, post, e, l⟩ := o
  subst e l
  simp [List.rightpad]

theorem Occurs.word {s : Evm.State} {i : Nat} {w : Word} (o : Occurs s.call.calldata i (Evm.wordBytes w))
    (fits : i < wordModulus) : wordAt s i = w := by
  obtain ⟨pre, post, e, l⟩ := o
  subst l
  exact wordAt_wire s pre post w e fits

/-- Memory at `ptr` holds the length word of `bs`, then `bs`. -/
def HoldsBytes (m : Nat → Evm.Byte) (ptr : Nat) (bs : Evm.Bytes) : Prop :=
  Evm.readWord m ptr = Word.ofNatModulo bs.length ∧ Evm.readBytes m (ptr + 32) bs.length = bs

theorem writeBytes_outside (m : Nat → Evm.Byte) (o i : Nat) (bytes : Evm.Bytes)
    (out : i < o ∨ o + bytes.length ≤ i) : Evm.writeBytes m o bytes i = m i := by
  unfold Evm.writeBytes; rw [dite_eq_right (by omega)]

theorem readBytes_congr {m m' : Nat → Evm.Byte} {o n : Nat} (same : ∀ i, o ≤ i → i < o + n → m i = m' i) :
    Evm.readBytes m o n = Evm.readBytes m' o n := by
  unfold Evm.readBytes
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  exact same _ (by omega) (by omega)

theorem readWord_congr {m m' : Nat → Evm.Byte} {o : Nat} (same : ∀ i, o ≤ i → i < o + 32 → m i = m' i) :
    Evm.readWord m o = Evm.readWord m' o := by
  unfold Evm.readWord; rw [readBytes_congr same]

theorem zeroFill_below (t : Evm.State) (p n i : Nat) (lt : i < p) : (zeroFill t p n).memory i = t.memory i := by
  unfold zeroFill
  split
  · rfl
  · exact writeBytes_outside _ _ _ _ (.inl lt)

theorem zeroFill_call (t : Evm.State) (p n : Nat) : (zeroFill t p n).call = t.call := by
  unfold zeroFill; split <;> rfl

theorem calldatacopy_eq (dst src size : Word) (s : Evm.State) :
    Evm.calldatacopy dst src size s = Evm.withMemory dst.val size.val s (fun t => .next none { t with memory := Evm.writeBytes t.memory dst.val (((s.call.calldata.drop src.val).take size.val).rightpad size.val 0) }) := rfl

/-- What `decodeBytesLike` leaves when the head at `ptr + off` holds `tail` and `ptr + tail` holds
`bs` padded: it returns, the memory at the old free pointer holds `bs`, the free pointer moves past
it, and memory below the old free pointer is kept, but for the free pointer's word. -/
theorem bytesLike_canonical (ptr off : Word) (s : Evm.State) (bs : Evm.Bytes) (tail : Nat)
    (head : Occurs s.call.calldata (ptr.val + off.val) (Evm.wordBytes (Word.ofNatModulo tail)))
    (body : Occurs s.call.calldata (ptr.val + tail) (padded bs))
    (short : s.call.calldata.length < wordModulus) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + 32 + 32 * Evm.StringMemory.slots bs < wordModulus) :
    BytesLikeDecodes ptr off s ∧
      HoldsBytes (bytesLikeDecodeState ptr off s).memory (freePtr s).val bs ∧
      (freePtr (bytesLikeDecodeState ptr off s)).val = (freePtr s).val + 32 + 32 * Evm.StringMemory.slots bs ∧
      (bytesLikeDecodeState ptr off s).call = s.call ∧
      (∀ i, i < (freePtr s).val → (i < 64 ∨ 96 ≤ i) → (bytesLikeDecodeState ptr off s).memory i = s.memory i) := by
  have hb := head.bound
  have bb := body.bound
  rw [padded_length] at bb
  simp only [Evm.wordBytes_length] at hb
  have slotsLe : bs.length ≤ 32 * Evm.StringMemory.slots bs := by simp only [Evm.StringMemory.slots]; omega
  have size : (Evm.calldatasize s).val = s.call.calldata.length := wordVal short
  have offAt : (ptr.add off).val = ptr.val + off.val := cursor_add_val _ _ (by omega)
  have tailV : (Word.ofNatModulo tail).val = tail := wordVal (by omega)
  have tailW : bytesLikeTail ptr off s = Word.ofNatModulo tail := by
    have := head.word (by omega)
    unfold bytesLikeTail; rw [← this]; unfold wordAt; congr 1
  have lenAt : Occurs s.call.calldata (ptr.val + tail) (Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs) := by
    have := body; unfold padded at this; exact this.left
  have tailAt : (ptr.add (Word.ofNatModulo tail)).val = ptr.val + tail := by
    rw [cursor_add_val _ _ (by omega), tailV]
  have lenW : bytesLikeLength ptr off s = Word.ofNatModulo bs.length := by
    have := lenAt.left.word (by omega)
    unfold bytesLikeLength; rw [tailW, ← this]; unfold wordAt; congr 1
    exact Fin.ext (by rw [tailAt]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have lenV : (Word.ofNatModulo bs.length).val = bs.length := wordVal (by omega)
  have totV : (bytesLikeTotal ptr off s).val = bs.length + 32 := by
    unfold bytesLikeTotal; rw [lenW, cursor_add_val _ _ (by rw [lenV]; change bs.length + 32 < wordModulus; omega), lenV]; rfl
  have slotsV : (bs.length + 32 + 31) / 32 * 32 = 32 + 32 * Evm.StringMemory.slots bs := by
    simp only [Evm.StringMemory.slots]; omega
  have roundV : (roundUp32 (bytesLikeTotal ptr off s)).val = 32 + 32 * Evm.StringMemory.slots bs := by
    rw [roundUp32_val _ (by rw [totV]; omega), totV, slotsV]
  have subV : ((roundUp32 (bytesLikeTotal ptr off s)).sub (bytesLikeTotal ptr off s)).val =
      32 * Evm.StringMemory.slots bs - bs.length := by
    show ((roundUp32 (bytesLikeTotal ptr off s)) - (bytesLikeTotal ptr off s)).val = _
    rw [(Fin.coe_sub_iff_le).mpr (by rw [Fin.le_def, roundV, totV]; omega), roundV, totV]; omega
  have fpTot : ((freePtr s).add (bytesLikeTotal ptr off s)).val = (freePtr s).val + bs.length + 32 := by
    rw [cursor_add_val _ _ (by rw [totV]; omega), totV]; omega
  have fpRound : ((freePtr s).add (roundUp32 (bytesLikeTotal ptr off s))).val =
      (freePtr s).val + 32 + 32 * Evm.StringMemory.slots bs := by
    rw [cursor_add_val _ _ (by rw [roundV]; omega), roundV]; omega
  have maxV : (Word.maximum.sub (Word.ofNatModulo 63)).val = wordModulus - 64 := rfl
  have decodes : BytesLikeDecodes ptr off s := {
    head := by rw [size]; omega
    body := by rw [size, tailW, tailV, lenW, lenV]; omega
    length := by rw [lenW, Fin.le_def, lenV, maxV]; omega
    alloc := by show (freePtr s).val ≤ _; rw [fpRound]; omega
    copy := by rw [totV]; omega
    zero := by rw [fpTot, subV]; omega
    short := short }
  refine ⟨decodes, ?_⟩
  -- The copy writes the length word and the bytes at the old free pointer.
  have sliceEq : ((s.call.calldata.drop (ptr.add (bytesLikeTail ptr off s)).val).take (bytesLikeTotal ptr off s).val).rightpad
      (bytesLikeTotal ptr off s).val 0 = Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs := by
    have := lenAt.slice
    simp only [List.length_append, Evm.wordBytes_length] at this
    rw [tailW, tailAt, totV, Nat.add_comm bs.length 32]; exact this
  have copied : bytesLikeCopied ptr off s =
      let s1 := storeAt (grow s 96) 64 ((freePtr s).add (roundUp32 (bytesLikeTotal ptr off s)))
      {s1 with memorySize := Evm.expandedSize s1.memorySize ((freePtr s).val + (bytesLikeTotal ptr off s).val),
               memory := Evm.writeBytes s1.memory (freePtr s).val (Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs)} := by
    dsimp only [bytesLikeCopied]
    rw [calldatacopy_eq]
    unfold Evm.withMemory
    rw [ite_eq_right (by rw [totV]; omega), ite_eq_left (by rw [totV]; omega)]
    simp only [nextState, storeAt, grow]
    rw [sliceEq]
  -- Below the zeros' start, the state's memory is the copy's.
  let M := Evm.writeBytes (Evm.writeWord s.memory 64 ((freePtr s).add (roundUp32 (bytesLikeTotal ptr off s))))
    (freePtr s).val (Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs)
  have copiedMem : (bytesLikeCopied ptr off s).memory = M := by rw [copied]; rfl
  have below : ∀ i, i < (freePtr s).val + bs.length + 32 → (bytesLikeDecodeState ptr off s).memory i = M i := by
    intro i lt
    unfold bytesLikeDecodeState
    rw [zeroFill_below _ _ _ _ (by rw [fpTot]; exact lt), copiedMem]
  have callEq : (bytesLikeDecodeState ptr off s).call = s.call := by
    unfold bytesLikeDecodeState
    rw [zeroFill_call, copied]
    rfl
  have lenBytes : (Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs).length = 32 + bs.length := by simp
  refine ⟨⟨?_, ?_⟩, ?_, callEq, ?_⟩
  · rw [readWord_congr (m' := M) (fun i _ h => below i (by omega))]
    have r := readBytes_writeBytes_inner (Evm.writeWord s.memory 64 ((freePtr s).add (roundUp32 (bytesLikeTotal ptr off s))))
      (freePtr s).val 0 32 (Evm.wordBytes (Word.ofNatModulo bs.length) ++ bs) (by rw [lenBytes]; omega)
    rw [Nat.add_zero, List.drop_zero, List.take_left' (Evm.wordBytes_length _)] at r
    show Evm.wordOfBytes (Evm.readBytes M (freePtr s).val 32) = _
    rw [r, Evm.wordOfBytes_wordBytes]
  · rw [readBytes_congr (m' := M) (fun i _ h => below i (by omega)), readBytes_writeBytes_inner _ _ _ _ _ (by rw [lenBytes]; omega)]
    simp
  · show (Evm.readWord (bytesLikeDecodeState ptr off s).memory 64).val = _
    rw [readWord_congr (m' := M) (fun i _ h => below i (by omega))]
    rw [Evm.readWord_writeBytes_disjoint _ _ _ _ (.inl (by omega)), Evm.readWord_writeWord, fpRound]
  · intro i lt out
    rw [below i (by omega)]
    show Evm.writeBytes (Evm.writeWord s.memory 64 _) (freePtr s).val _ i = s.memory i
    rw [writeBytes_outside _ _ _ _ (.inl lt)]
    unfold Evm.writeWord
    exact writeBytes_outside _ _ _ _ (by simp; omega)

open Tactic (storageRef)

/-- A calldata array's tail: its length word, its elements' head words `hs`, then their tails `ts`. -/
def arrayBody (hs : List Word) (ts : Evm.Bytes) : Evm.Bytes :=
  Evm.wordBytes (Word.ofNatModulo hs.length) ++ hs.flatMap Evm.wordBytes ++ ts

/-- An argument on the wire, by its decoder: a one-word leaf, a bytes-like value at the element type
`elem` (decoded into memory), a pair (two consecutive fields of one field list), a dynamic tuple of a
field list (one field: an offset word, the list in the tail), a `TupleValue` of a tuple (laid
out as the tuple), and a calldata array of `elem` (an offset word; the tail `arrayBody hs ts`,
which decoding leaves in calldata). -/
inductive Arg where
  | uint (w : Word)
  | address (w : Word)
  | bytesLike (elem : TypeSystem.Ty) (bs : Evm.Bytes)
  | pair (a b : Arg)
  | tuple (a : Arg)
  | wrap (ty : TypeSystem.Ty) (a : Arg)
  | array (elem : TypeSystem.Ty) (hs : List Word) (ts : Evm.Bytes)

namespace Arg

/-- The head width of a field list. -/
def headSize : Arg → Nat
  | uint _ | address _ | bytesLike .. | tuple _ | array .. => 32
  | pair a b => a.headSize + b.headSize
  | wrap _ a => a.headSize

mutual
/-- The heads and the tails of a field list whose tails start `o` bytes after the list's start. -/
def parts : Arg → Nat → Evm.Bytes × Evm.Bytes
  | uint w, _ | address w, _ => (Evm.wordBytes w, [])
  | bytesLike _ bs, o => (Evm.wordBytes (Word.ofNatModulo o), padded bs)
  | pair a b, o => ((parts a o).1 ++ (parts b (o + (parts a o).2.length)).1,
      (parts a o).2 ++ (parts b (o + (parts a o).2.length)).2)
  | tuple a, o => (Evm.wordBytes (Word.ofNatModulo o), encode a)
  | wrap _ a, o => parts a o
  | array _ hs ts, o => (Evm.wordBytes (Word.ofNatModulo o), arrayBody hs ts)
/-- A field list's encoding: its heads, then its tails. -/
def encode (a : Arg) : Evm.Bytes := (parts a a.headSize).1 ++ (parts a a.headSize).2
end

/-- The length of a field list's tails. -/
def tailSize : Arg → Nat
  | uint _ | address _ => 0
  | bytesLike _ bs => (padded bs).length
  | pair a b => a.tailSize + b.tailSize
  | tuple a => a.encode.length
  | wrap _ a => a.tailSize
  | array _ hs ts => (arrayBody hs ts).length

/-- The memory a field list's bytes-like values take when decoded. -/
def alloc : Arg → Nat
  | uint _ | address _ | array .. => 0
  | bytesLike _ bs => 32 + 32 * Evm.StringMemory.slots bs
  | pair a b => a.alloc + b.alloc
  | tuple a | wrap _ a => a.alloc

/-- The free pointer after decoding from `fp`: past each bytes-like value. -/
def ptrAfter : Arg → Word → Word
  | uint _, fp | address _, fp | array .., fp => fp
  | bytesLike _ bs, fp => fp.add (Word.ofNatModulo (32 + 32 * Evm.StringMemory.slots bs))
  | pair a b, fp => b.ptrAfter (a.ptrAfter fp)
  | tuple a, fp | wrap _ a, fp => a.ptrAfter fp

/-- The decoded value when the free pointer is `fp` and the field list's tails start at the calldata
position `t`: a calldata array's handle is its tail's position. -/
noncomputable def value : Arg → Word → Nat → Value
  | uint w, _, _ => uintValue w
  | address w, _, _ => addressValue w
  | bytesLike elem _, fp, _ => storageRef Sol.Std.std.memory.id elem fp
  | pair a b, fp, t => .product (a.value fp t) (b.value (a.ptrAfter fp) (t + a.tailSize))
  | tuple a, fp, t => a.value fp (t + a.headSize)
  | wrap ty a, fp, t => tupleValue ty (a.value fp t)
  | array elem _ _, _, t => calldataArray elem (Word.ofNatModulo t)

/-- Memory from `fp` holds the decoded bytes-like values. -/
def Holds : Arg → (Nat → Evm.Byte) → Nat → Prop
  | uint _, _, _ | address _, _, _ | array .., _, _ => True
  | bytesLike _ bs, m, fp => HoldsBytes m fp bs
  | pair a b, m, fp => a.Holds m fp ∧ b.Holds m (fp + a.alloc)
  | tuple a, m, fp | wrap _ a, m, fp => a.Holds m fp

/-- `Holds` with each bytes-like value at the pointer its decoded value names. -/
def HoldsAt : Arg → (Nat → Evm.Byte) → Word → Prop
  | uint _, _, _ | address _, _, _ | array .., _, _ => True
  | bytesLike _ bs, m, fp => HoldsBytes m fp.val bs
  | pair a b, m, fp => a.HoldsAt m fp ∧ b.HoldsAt m (a.ptrAfter fp)
  | tuple a, m, fp | wrap _ a, m, fp => a.HoldsAt m fp

/-- Every address word is clean. -/
def Clean : Arg → Prop
  | uint _ | bytesLike .. | array .. => True
  | address w => AddressClean w
  | pair a b => a.Clean ∧ b.Clean
  | tuple a | wrap _ a => a.Clean

/-- The field list's heads at `ptr + off` and its tails at `ptr + o`. -/
def Layout (cd : Evm.Bytes) (ptr off o : Nat) (a : Arg) : Prop :=
  Occurs cd (ptr + off) (a.parts o).1 ∧ Occurs cd (ptr + o) (a.parts o).2

/-- What decoding leaves: the call kept, the free pointer moved past the values, memory below the
old free pointer kept but for the free pointer's word, and the values held from it. -/
def Post (a : Arg) (s t : Evm.State) : Prop :=
  t.call = s.call ∧ (freePtr t).val = (freePtr s).val + a.alloc ∧
    (∀ i, i < (freePtr s).val → (i < 64 ∨ 96 ≤ i) → t.memory i = s.memory i) ∧
    a.Holds t.memory (freePtr s).val

/-- Each calldata array's tail lies in `cd` where its handle points, when the field list's tails
start at `t`. -/
def ArraysAt : Arg → Evm.Bytes → Nat → Prop
  | uint _, _, _ | address _, _, _ | bytesLike .., _, _ => True
  | pair a b, cd, t => a.ArraysAt cd t ∧ b.ArraysAt cd (t + a.tailSize)
  | tuple a, cd, t => a.ArraysAt cd (t + a.headSize)
  | wrap _ a, cd, t => a.ArraysAt cd t
  | array _ hs ts, cd, t => Occurs cd t (arrayBody hs ts)

end Arg

/-- A decode node `read`, `fits` decodes `a` on its canonical layout. -/
def Canon (read : DecodeRead) (fits : Evm.State → Word → Word → Prop) (a : Arg) : Prop :=
  ∀ (s : Evm.State) (ptr off : Word) (o : Nat), a.Layout s.call.calldata ptr.val off.val o →
    s.call.calldata.length < wordModulus → 96 ≤ (freePtr s).val →
    (freePtr s).val + a.alloc < wordModulus → a.Clean →
    fits s ptr off ∧ (read s ptr off).1 = .ok (a.value (freePtr s) (ptr.val + o)) ∧ a.Post s (read s ptr off).2

namespace Arg

theorem parts_fst_length (a : Arg) (o : Nat) : (a.parts o).1.length = a.headSize := by
  induction a generalizing o with
  | uint _ | address _ | bytesLike _ _ | tuple _ | array _ _ _ => simp [parts, headSize]
  | pair a b iha ihb => simp [parts, headSize, iha, ihb]
  | wrap _ a ih => simp [parts, headSize, ih]

theorem parts_snd_length (a : Arg) (o : Nat) : (a.parts o).2.length = a.tailSize := by
  induction a generalizing o with
  | uint _ | address _ | bytesLike _ _ | tuple _ | array _ _ _ => simp [parts, tailSize]
  | pair a b iha ihb => simp [parts, tailSize, iha, ihb]
  | wrap _ a ih => simp [parts, tailSize, ih]

theorem ptrAfter_val (a : Arg) (fp : Word) (fits : fp.val + a.alloc < wordModulus) :
    (a.ptrAfter fp).val = fp.val + a.alloc := by
  induction a generalizing fp with
  | uint _ | address _ | array _ _ _ => rfl
  | bytesLike _ bs =>
    simp only [ptrAfter, alloc] at fits ⊢
    rw [cursor_add_val _ _ (by rw [wordVal (by omega)]; omega), wordVal (by omega)]
  | pair a b iha ihb =>
    simp only [ptrAfter, alloc] at fits ⊢
    rw [ihb _ (by rw [iha _ (by omega)]; omega), iha _ (by omega)]; omega
  | tuple a ih | wrap _ a ih => exact ih fp fits

theorem holds_congr (a : Arg) {m m' : Nat → Evm.Byte} {fp : Nat}
    (same : ∀ i, fp ≤ i → i < fp + a.alloc → m' i = m i) (h : a.Holds m fp) : a.Holds m' fp := by
  induction a generalizing fp with
  | uint _ | address _ | array _ _ _ => trivial
  | bytesLike _ bs =>
    simp only [Holds, alloc] at h same ⊢
    obtain ⟨len, body⟩ := h
    have slotsLe : bs.length ≤ 32 * Evm.StringMemory.slots bs := by simp only [Evm.StringMemory.slots]; omega
    refine ⟨?_, ?_⟩
    · rw [readWord_congr (m' := m) (fun i h1 h2 => same i h1 (by omega))]; exact len
    · rw [readBytes_congr (m' := m) (fun i h1 h2 => same i (by omega) (by omega))]; exact body
  | pair a b iha ihb =>
    simp only [Holds, alloc] at h same ⊢
    exact ⟨iha (fun i h1 h2 => same i h1 (by omega)) h.1, ihb (fun i h1 h2 => same i (by omega) (by omega)) h.2⟩
  | tuple a ih | wrap _ a ih => exact ih same h

end Arg

theorem Arg.post_self {a : Arg} {s : Evm.State} (z : a.alloc = 0) (h : a.Holds s.memory (freePtr s).val) :
    a.Post s s :=
  ⟨rfl, by rw [z, Nat.add_zero], fun _ _ _ => rfl, h⟩

theorem ofNatModulo_freePtr (s : Evm.State) : Word.ofNatModulo (freePtr s).val = freePtr s :=
  Fin.ext (Nat.mod_eq_of_lt (freePtr s).isLt)

theorem canon_uint (w : Word) : Canon UintDecode.read UintDecode.fits (.uint w) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, -⟩ := lay
  have hb := hd.bound
  simp only [Arg.parts, Evm.wordBytes_length] at hb hd
  have word : wordAt s (ptr.val + off.val) = w := hd.word (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show ptr.val + off.val + 32 ≤ (Evm.calldatasize s).val
    rw [show (Evm.calldatasize s).val = s.call.calldata.length from wordVal short]; omega
  · show decodedResult (FlatArgs.uint.read s (ptr.val + off.val)) = _
    rw [FlatArgs.read_uint, word]; rfl
  · show Arg.Post _ s (decodedState (FlatArgs.uint.read s (ptr.val + off.val)) s)
    rw [FlatArgs.read_uint]
    exact Arg.post_self rfl trivial

theorem canon_address (w : Word) : Canon AddressDecode.read AddressDecode.fits (.address w) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, -⟩ := lay
  have hb := hd.bound
  simp only [Arg.parts, Evm.wordBytes_length] at hb hd
  have word : wordAt s (ptr.val + off.val) = w := hd.word (by omega)
  have c : (wordAt s (ptr.val + off.val)).val < 2^160 := by rw [word]; exact (addressClean_iff w).mp clean
  refine ⟨?_, ?_, ?_⟩
  · show ptr.val + off.val + 32 ≤ (Evm.calldatasize s).val
    rw [show (Evm.calldatasize s).val = s.call.calldata.length from wordVal short]; omega
  · show decodedResult (FlatArgs.address.read s (ptr.val + off.val)) = _
    rw [FlatArgs.read_address, ite_eq_left c, word]; rfl
  · show Arg.Post _ s (decodedState (FlatArgs.address.read s (ptr.val + off.val)) s)
    rw [FlatArgs.read_address, ite_eq_left c]
    exact Arg.post_self rfl trivial

/-- A bytes-like node: `decodeBytesLike`'s outcome (`solcore_abi_decode_bytes_like`). -/
theorem canon_bytesLike (elem : TypeSystem.Ty) (bs : Evm.Bytes) :
    Canon (fun s ptr off => (.ok (storageRef Sol.Std.std.memory.id elem (freePtr s)), bytesLikeDecodeState ptr off s))
      (fun s ptr off => BytesLikeDecodes ptr off s) (.bytesLike elem bs) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, tl⟩ := lay
  simp only [Arg.parts] at hd tl
  simp only [Arg.alloc] at room
  obtain ⟨dec, holds, fp, call, frame⟩ := bytesLike_canonical ptr off s bs o hd tl short above (by omega)
  refine ⟨dec, rfl, call, ?_, frame, holds⟩
  · rw [fp]; simp [Arg.alloc]; omega

/-- A `TupleValue` node reads its tuple and wraps it. -/
theorem canon_wrap {rt : DecodeRead} {ft : Evm.State → Word → Word → Prop} {a : Arg} (ty : TypeSystem.Ty)
    (ca : Canon rt ft a) : Canon (tupleValueRead ty rt) ft (.wrap ty a) := by
  intro s ptr off o lay short above room clean
  have lay' : a.Layout s.call.calldata ptr.val off.val o := by simpa only [Arg.Layout, Arg.parts] using lay
  obtain ⟨f, r, post⟩ := ca s ptr off o lay' short above room clean
  refine ⟨f, ?_, ?_⟩
  · simp only [tupleValueRead]
    rcases e : rt s ptr off with ⟨x, t⟩
    rw [e] at r; simp only at r; subst r; rfl
  · simp only [tupleValueRead]
    rcases e : rt s ptr off with ⟨x, t⟩
    rw [e] at post r
    cases x <;> exact post

/-- A pair node reads its left half, then its right half after the left half's head. -/
theorem canon_pair {ra rb : DecodeRead} {fa fb : Evm.State → Word → Word → Prop} {a b : Arg} {width : Word}
    (ca : Canon ra fa a) (cb : Canon rb fb b) (w : width.val = a.headSize) :
    Canon (pairRead ra rb width) (pairFits fa ra fb width) (.pair a b) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, tl⟩ := lay
  simp only [Arg.parts] at hd tl
  have hdA := hd.left
  have hdB := hd.right
  have tlA := tl.left
  have tlB := tl.right
  have bound := hd.bound
  simp only [List.length_append, Arg.parts_fst_length] at bound hdB
  simp only [Arg.alloc] at room
  obtain ⟨fA, rA, callA, fpA, frameA, holdsA⟩ := ca s ptr off o ⟨hdA, tlA⟩ short above (by omega) clean.1
  have ea : ra s ptr off = (.ok (a.value (freePtr s) (ptr.val + o)), (ra s ptr off).2) := Prod.ext rA rfl
  generalize (ra s ptr off).2 = t at ea callA fpA frameA holdsA
  have offW : (off.add width).val = off.val + a.headSize := by
    rw [cursor_add_val _ _ (by omega), w]
  have layB : b.Layout t.call.calldata ptr.val (off.add width).val (o + ((a.parts o).2).length) := by
    rw [callA, offW]; unfold Arg.Layout
    exact ⟨by rw [← Nat.add_assoc]; exact hdB, by rw [← Nat.add_assoc]; exact tlB⟩
  obtain ⟨fB, rB, callB, fpB, frameB, holdsB⟩ :=
    cb t ptr (off.add width) _ layB (by rw [callA]; exact short) (by omega) (by omega) clean.2
  have eb : rb t ptr (off.add width) = (.ok (b.value (freePtr t) (ptr.val + (o + ((a.parts o).2).length))),
    (rb t ptr (off.add width)).2) := Prod.ext rB rfl
  generalize (rb t ptr (off.add width)).2 = u at eb callB fpB frameB holdsB
  have e := pairRead_ok_ok ea eb
  refine ⟨⟨fA, fun x t' e' => ?_⟩, ?_, ?_⟩
  · rw [ea] at e'; cases e'; exact fB
  · have fpW : freePtr t = a.ptrAfter (freePtr s) :=
      Fin.ext (by rw [fpA, Arg.ptrAfter_val _ _ (by omega)])
    rw [e, fpW, Arg.parts_snd_length, ← Nat.add_assoc]; rfl
  · rw [e]
    refine ⟨callB.trans callA, by rw [fpB, fpA]; simp only [Arg.alloc]; omega, ?_, ?_, ?_⟩
    · intro i lt out
      rw [frameB i (by omega) out, frameA i lt out]
    · exact Arg.holds_congr a (fun i h1 h2 => frameB i (by omega) (.inr (by omega))) holdsA
    · rw [← fpA]; exact holdsB

/-- A dynamic tuple node reads its offset word, then its field list at the offset. -/
theorem canon_tuple {ra : DecodeRead} {fa : Evm.State → Word → Word → Prop} {a : Arg}
    (ca : Canon ra fa a) : Canon (tailRead ra) (tailFits fa) (.tuple a) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, tl⟩ := lay
  simp only [Arg.parts, Arg.encode] at hd tl
  have hb := hd.bound
  have tb := tl.bound
  simp only [Evm.wordBytes_length, List.length_append] at hb tb
  have size : (Evm.calldatasize s).val = s.call.calldata.length := wordVal short
  have offAt : (ptr.add off).val = ptr.val + off.val := cursor_add_val _ _ (by omega)
  have oV : (Word.ofNatModulo o).val = o := wordVal (by omega)
  have lw : Evm.calldataload (ptr.add off) s = Word.ofNatModulo o := by
    have := hd.word (by omega)
    rw [← this]; unfold wordAt; congr 1
  have ptrAt : (ptr.add (Word.ofNatModulo o)).val = ptr.val + o := by rw [cursor_add_val _ _ (by omega), oV]
  have layC : a.Layout s.call.calldata (ptr.add (Word.ofNatModulo o)).val Word.zero.val a.headSize := by
    rw [ptrAt]
    refine ⟨?_, ?_⟩
    · exact tl.left
    · have := tl.right; rw [Arg.parts_fst_length] at this; exact this
  obtain ⟨f, r, post⟩ := ca s _ _ _ layC short above room clean
  refine ⟨⟨by rw [size]; omega, by rw [lw, oV, size]; omega, by rw [lw]; exact f⟩, ?_, ?_⟩
  · show (ra s (ptr.add (Evm.calldataload (ptr.add off) s)) Word.zero).1 = _
    rw [lw]; rw [ptrAt] at r; exact r
  · show Arg.Post _ s (ra s (ptr.add (Evm.calldataload (ptr.add off) s)) Word.zero).2
    rw [lw]; exact post

/-- Calldata of the selector `sel` and the canonical encoding of the arguments `a`. -/
def canonicalCall (sel : Word) (a : Arg) : Evm.Bytes := selectorBytes sel ++ a.encode

theorem selectorBytes_length (sel : Word) : (selectorBytes sel).length = 4 := by
  simp [selectorBytes, errorBytes]

/-- `abi_decode` at byte four on canonical calldata: the decoder node fits, returns the arguments'
value and leaves the bytes-like values in memory from the free pointer. -/
theorem canon_call {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} {a : Arg}
    (c : Canon read fits a) (s : Evm.State) (sel : Word) (wire : s.call.calldata = canonicalCall sel a)
    (short : s.call.calldata.length < wordModulus) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + a.alloc < wordModulus) (clean : a.Clean) :
    fits s (Word.ofNatModulo 4) Word.zero ∧
      (read s (Word.ofNatModulo 4) Word.zero).1 = .ok (a.value (freePtr s) (4 + a.headSize)) ∧
      a.Post s (read s (Word.ofNatModulo 4) Word.zero).2 := by
  have occ : Occurs s.call.calldata 4 ((a.parts a.headSize).1 ++ (a.parts a.headSize).2) :=
    ⟨selectorBytes sel, [], by rw [wire, canonicalCall, Arg.encode, List.append_nil], selectorBytes_length sel⟩
  have heads := occ.left
  have tails := occ.right
  rw [Arg.parts_fst_length] at tails
  exact c s _ _ a.headSize ⟨heads, tails⟩ short above room clean

theorem Arg.headSize_le_encode (a : Arg) : a.headSize ≤ a.encode.length := by
  rw [Arg.encode, List.length_append, Arg.parts_fst_length]; omega

/-- The size of canonical calldata. -/
theorem canonical_size {s : Evm.State} {sel : Word} {a : Arg} (wire : s.call.calldata = canonicalCall sel a)
    (short : s.call.calldata.length < wordModulus) : (Evm.calldatasize s).val = 4 + a.encode.length := by
  rw [show (Evm.calldatasize s).val = s.call.calldata.length from wordVal short, wire, canonicalCall,
    List.length_append, selectorBytes_length]

theorem holdsAt_of (a : Arg) (m : Nat → Evm.Byte) (fp : Word) (fits : fp.val + a.alloc < wordModulus)
    (h : a.Holds m fp.val) : a.HoldsAt m fp := by
  induction a generalizing fp with
  | uint _ | address _ | array _ _ _ => trivial
  | bytesLike _ bs => exact h
  | pair a b iha ihb =>
    simp only [Arg.alloc] at fits
    obtain ⟨ha, hb⟩ := h
    have after := Arg.ptrAfter_val a fp (by omega)
    refine ⟨iha fp (by omega) ha, ihb _ (by rw [after]; omega) ?_⟩
    rw [after]; exact hb
  | tuple a ih | wrap _ a ih => exact ih fp fits h

/-- Canonical calldata starts with the selector. -/
theorem canonicalWire_header {s : Evm.State} {sel : Word} {a : Arg} (wire : s.call.calldata = canonicalCall sel a) :
    s.call.calldata.take 4 = selectorBytes sel := by
  rw [wire, canonicalCall, ← selectorBytes_length sel, List.take_left]

/-- After `abi_decode` on canonical calldata, memory holds the bytes-like arguments from the old free
pointer. -/
theorem canon_holds {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} {a : Arg}
    (c : Canon read fits a) (s : Evm.State) (sel : Word) (wire : s.call.calldata = canonicalCall sel a)
    (short : s.call.calldata.length < wordModulus) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + a.alloc < wordModulus) (clean : a.Clean) :
    a.Holds (read s (Word.ofNatModulo 4) Word.zero).2.memory (freePtr s).val :=
  (canon_call c s sel wire short above room clean).2.2.2.2.2

/-- `canon_holds` at the pointers the decoded value names. -/
theorem canon_holds_at {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} {a : Arg}
    (c : Canon read fits a) (s : Evm.State) (sel : Word) (wire : s.call.calldata = canonicalCall sel a)
    (short : s.call.calldata.length < wordModulus) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + a.alloc < wordModulus) (clean : a.Clean) :
    a.HoldsAt (read s (Word.ofNatModulo 4) Word.zero).2.memory (freePtr s) :=
  holdsAt_of a _ _ room (canon_holds c s sel wire short above room clean)

/-! Calldata arrays. A calldata array's decode node checks the head and gives the handle, the tail's
position, leaving the state; its elements stay in calldata (`ArraysAt`). A method reads element
`i` by decoding it from the array's tail (`ArrayAt`, `canon_element`). -/

theorem flatMap_wordBytes_length (hs : List Word) : (hs.flatMap Evm.wordBytes).length = 32 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h t ih => simp only [List.flatMap_cons, List.length_append, Evm.wordBytes_length, ih, List.length_cons]; omega

theorem arrayBody_length (hs : List Word) (ts : Evm.Bytes) :
    (arrayBody hs ts).length = 32 + 32 * hs.length + ts.length := by
  simp only [arrayBody, List.length_append, Evm.wordBytes_length, flatMap_wordBytes_length]

theorem canonMul32_val (n : Word) (lt : 32 * n.val < wordModulus) :
    (n.mul (Word.ofNatModulo 32)).val = 32 * n.val := by
  show (n.val * ((32 : Nat) % wordModulus)) % wordModulus = _
  rw [Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]; omega

/-- A calldata array's node (`solcore_calldata_array`'s `L.Decode`): its read gives the handle of the
tail the head word points at and leaves the state; it fits when the head, the length word and the
elements' heads lie in calldata and the heads' size does not wrap. -/
theorem canon_array {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} (d : TypeSystem.Ty)
    (hs : List Word) (ts : Evm.Bytes) {width : Word} (w32 : width = Word.ofNatModulo 32)
    (hr : ∀ s p0 head, read s p0 head =
      (.ok (calldataArray d (p0.add (Evm.calldataload (p0.add head) s))), s))
    (hf : ∀ s p0 head, p0.val + head.val + 32 ≤ (Evm.calldatasize s).val →
      p0.val + (Evm.calldataload (p0.add head) s).val + 32 ≤ (Evm.calldatasize s).val →
      HeadFits (Evm.calldataload (p0.add (Evm.calldataload (p0.add head) s)) s) width →
      ((p0.add (Evm.calldataload (p0.add head) s)).add (Word.ofNatModulo 32)).val +
        ((Evm.calldataload (p0.add (Evm.calldataload (p0.add head) s)) s).mul width).val ≤
          (Evm.calldatasize s).val →
      fits s p0 head) :
    Canon read fits (.array d hs ts) := by
  intro s ptr off o lay short above room clean
  obtain ⟨hd, tl⟩ := lay
  simp only [Arg.parts] at hd tl
  have hb := hd.bound
  have tb := tl.bound
  rw [arrayBody_length] at tb
  simp only [Evm.wordBytes_length] at hb
  have size : (Evm.calldatasize s).val = s.call.calldata.length := wordVal short
  have oV : (Word.ofNatModulo o).val = o := wordVal (by omega)
  have lw : Evm.calldataload (ptr.add off) s = Word.ofNatModulo o := by
    have := hd.word (by omega)
    rw [← this]; unfold wordAt; congr 1
  have ptrAt : (ptr.add (Word.ofNatModulo o)).val = ptr.val + o := by rw [cursor_add_val _ _ (by omega), oV]
  have lenOcc : Occurs s.call.calldata (ptr.val + o) (Evm.wordBytes (Word.ofNatModulo hs.length)) := by
    have := tl; unfold arrayBody at this; exact this.left.left
  have nw : Evm.calldataload (ptr.add (Word.ofNatModulo o)) s = Word.ofNatModulo hs.length := by
    have := lenOcc.word (by omega)
    rw [← this]; unfold wordAt; congr 1
    exact Fin.ext (by rw [ptrAt]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have nV : (Word.ofNatModulo hs.length).val = hs.length := wordVal (by omega)
  have mx : (Word.maximum.udiv (Word.ofNatModulo 32)).val = (wordModulus - 1) / 32 := by decide
  refine ⟨hf s ptr off ?_ ?_ ?_ ?_, ?_, ?_⟩
  · rw [size]; omega
  · rw [lw, oV, size]; omega
  · rw [lw, nw, w32]; right; rw [Fin.le_def, nV, mx]; omega
  · rw [lw, nw, w32, canonMul32_val _ (by rw [nV]; omega), nV, cursor_add_val _ _ (by rw [ptrAt, wordVal (by decide)]; omega),
      ptrAt, size]
    show ptr.val + o + 32 + 32 * hs.length ≤ _
    omega
  · rw [hr, lw]
    exact congrArg (fun w => Except.ok (calldataArray d w)) (Fin.ext (by rw [ptrAt, wordVal (by omega)]))
  · rw [hr]; exact Arg.post_self rfl trivial

theorem Arg.arraysAt_of_layout (a : Arg) {cd : Evm.Bytes} {ptr off o : Nat} (lay : a.Layout cd ptr off o) :
    a.ArraysAt cd (ptr + o) := by
  induction a generalizing ptr off o with
  | uint _ | address _ | bytesLike _ _ => trivial
  | array _ hs ts => simpa only [Arg.ArraysAt, Arg.parts] using lay.2
  | wrap _ a ih => exact ih (off := off) (by simpa only [Arg.Layout, Arg.parts] using lay)
  | pair a b iha ihb =>
    obtain ⟨hd, tl⟩ := lay
    simp only [Arg.parts] at hd tl
    refine ⟨iha ⟨hd.left, tl.left⟩, ?_⟩
    have hdB := hd.right
    have tlB := tl.right
    rw [Arg.parts_fst_length] at hdB
    have := ihb (ptr := ptr) (off := off + a.headSize) (o := o + ((a.parts o).2).length)
      ⟨by rw [← Nat.add_assoc]; exact hdB, by rw [← Nat.add_assoc]; exact tlB⟩
    rwa [Arg.parts_snd_length, ← Nat.add_assoc] at this
  | tuple a ih =>
    obtain ⟨-, tl⟩ := lay
    simp only [Arg.parts, Arg.encode] at tl
    have tlB := tl.right
    rw [Arg.parts_fst_length] at tlB
    exact ih (ptr := ptr + o) (off := 0) (o := a.headSize) ⟨by simpa using tl.left, tlB⟩

/-- After `abi_decode` on canonical calldata, each calldata array's tail lies where its handle
points. -/
theorem canon_arrays {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} {a : Arg}
    (c : Canon read fits a) (s : Evm.State) (sel : Word) (wire : s.call.calldata = canonicalCall sel a)
    (short : s.call.calldata.length < wordModulus) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + a.alloc < wordModulus) (clean : a.Clean) :
    a.ArraysAt (read s (Word.ofNatModulo 4) Word.zero).2.call.calldata (4 + a.headSize) := by
  rw [(canon_call c s sel wire short above room clean).2.2.1]
  have occ : Occurs s.call.calldata 4 ((a.parts a.headSize).1 ++ (a.parts a.headSize).2) :=
    ⟨selectorBytes sel, [], by rw [wire, canonicalCall, Arg.encode, List.append_nil], selectorBytes_length sel⟩
  have tails := occ.right
  rw [Arg.parts_fst_length] at tails
  exact a.arraysAt_of_layout (off := 0) ⟨by simpa using occ.left, tails⟩

/-- Calldata holds a calldata array's tail at `ptr`, the handle a method is given. -/
def ArrayAt (cd : Evm.Bytes) (ptr : Word) (hs : List Word) (ts : Evm.Bytes) : Prop :=
  Occurs cd ptr.val (arrayBody hs ts) ∧ cd.length < wordModulus

theorem arrayAt_of {cd : Evm.Bytes} {t : Nat} {hs : List Word} {ts : Evm.Bytes} (o : Occurs cd t (arrayBody hs ts))
    (short : cd.length < wordModulus) : ArrayAt cd (Word.ofNatModulo t) hs ts := by
  have := o.bound
  exact ⟨by rw [wordVal (by omega)]; exact o, short⟩

namespace Arg

/-- A list of dynamic tuples' head words, each an offset from the list's start, and their tails,
the first tail `o` bytes after the start. -/
def listParts : List Arg → Nat → List Word × Evm.Bytes
  | [], _ => ([], [])
  | e :: es, o => (Word.ofNatModulo o :: (listParts es (o + e.encode.length)).1,
      e.encode ++ (listParts es (o + e.encode.length)).2)

/-- The offset of the `i`-th tuple's tail. -/
def listOffset : List Arg → Nat → Nat → Nat
  | [], o, _ | _ :: _, o, 0 => o
  | e :: es, o, i + 1 => listOffset es (o + e.encode.length) i

/-- The elements' head words and tails of the calldata array of the dynamic tuples `es`. -/
def offsets (es : List Arg) : List Word := (listParts es (32 * es.length)).1
def tails (es : List Arg) : Evm.Bytes := (listParts es (32 * es.length)).2

theorem listParts_length (es : List Arg) (o : Nat) : (listParts es o).1.length = es.length := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih => simp [listParts, ih]

theorem element_layout (es : List Arg) {cd : Evm.Bytes} {base off o : Nat}
    (hd : Occurs cd (base + off) ((listParts es o).1.flatMap Evm.wordBytes))
    (tl : Occurs cd (base + o) (listParts es o).2) {i : Nat} {e : Arg} (get : es[i]? = some e) :
    (tuple e).Layout cd base (off + 32 * i) (listOffset es o i) := by
  induction es generalizing off o i with
  | nil => simp at get
  | cons x xs ih =>
    simp only [listParts, List.flatMap_cons] at hd tl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst get
      exact ⟨by simpa [parts, listOffset] using hd.left, by simpa [parts, listOffset] using tl.left⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at get
      have hdR := hd.right
      have tlR := tl.right
      simp only [Evm.wordBytes_length] at hdR
      have := ih (off := off + 32) (o := o + x.encode.length) (by rw [← Nat.add_assoc]; exact hdR)
        (by rw [← Nat.add_assoc]; exact tlR) get
      simp only [listOffset]
      rwa [show off + 32 + 32 * i = off + 32 * (i + 1) by omega] at this

end Arg

/-- Element `i` of a calldata array of the dynamic tuples `es`: the element's node at the elements'
start and the `i`-th head word decodes `es[i]` from its canonical layout. -/
theorem canon_element {read : DecodeRead} {fits : Evm.State → Word → Word → Prop} {es : List Arg} {e : Arg}
    {s : Evm.State} {ptr i : Word} (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es))
    (get : es[i.val]? = some e) (c : Canon read fits (.tuple e)) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + e.alloc < wordModulus) (clean : e.Clean) :
    fits s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32)) ∧
      (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).1 =
        .ok (e.value (freePtr s) (ptr.val + 32 + Arg.listOffset es (32 * es.length) i.val + e.headSize)) ∧
      (Arg.tuple e).Post s (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2 := by
  obtain ⟨occ, short⟩ := arr
  have b := occ.bound
  rw [arrayBody_length, Arg.offsets, Arg.listParts_length] at b
  have lt : i.val < es.length := (List.getElem?_eq_some_iff.mp get).1
  have body : Occurs s.call.calldata ptr.val
      ((Evm.wordBytes (Word.ofNatModulo (Arg.offsets es).length) ++ (Arg.offsets es).flatMap Evm.wordBytes) ++
        Arg.tails es) := occ
  have heads := body.left.right
  have tails := body.right
  simp only [Evm.wordBytes_length, List.length_append, flatMap_wordBytes_length, Arg.offsets,
    Arg.listParts_length] at heads tails
  have lay := Arg.element_layout es (base := ptr.val + 32) (off := 0) (o := 32 * es.length)
    (by simpa [Arg.offsets] using heads) (by simpa [Arg.tails, Nat.add_assoc] using tails) get
  have ptrV : (ptr.add (Word.ofNatModulo 32)).val = ptr.val + 32 := by
    rw [cursor_add_val _ _ (by rw [wordVal (by decide)]; omega), wordVal (by decide)]
  have iV : (i.mul (Word.ofNatModulo 32)).val = 32 * i.val := canonMul32_val i (by omega)
  have lay' : (Arg.tuple e).Layout s.call.calldata (ptr.add (Word.ofNatModulo 32)).val
      (i.mul (Word.ofNatModulo 32)).val (Arg.listOffset es (32 * es.length) i.val) := by
    rw [ptrV, iV]; simpa using lay
  obtain ⟨f, r, post⟩ := c s _ _ _ lay' short above room clean
  refine ⟨f, ?_, post⟩
  rw [r, ptrV]; rfl

/-- The array facts the element read checks: the length word, and the heads in calldata. -/
theorem ArrayAt.facts {s : Evm.State} {ptr : Word} {es : List Arg}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es)) :
    Evm.calldataload ptr s = Word.ofNatModulo es.length ∧ ptr.val + 32 ≤ (Evm.calldatasize s).val ∧
      HeadFits (Evm.calldataload ptr s) (Word.ofNatModulo 32) ∧
      (ptr.add (Word.ofNatModulo 32)).val + ((Evm.calldataload ptr s).mul (Word.ofNatModulo 32)).val ≤
        (Evm.calldatasize s).val := by
  obtain ⟨occ, short⟩ := arr
  have b := occ.bound
  rw [arrayBody_length, Arg.offsets, Arg.listParts_length] at b
  have size : (Evm.calldatasize s).val = s.call.calldata.length := wordVal short
  have lenOcc : Occurs s.call.calldata ptr.val (Evm.wordBytes (Word.ofNatModulo es.length)) := by
    have := occ; unfold arrayBody at this; rw [Arg.offsets, Arg.listParts_length] at this; exact this.left.left
  have nw : Evm.calldataload ptr s = Word.ofNatModulo es.length := by
    have := lenOcc.word (by omega)
    rw [← this]; unfold wordAt; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ptr.isLt).symm
  have nV : (Word.ofNatModulo es.length).val = es.length := wordVal (by omega)
  have mx : (Word.maximum.udiv (Word.ofNatModulo 32)).val = (wordModulus - 1) / 32 := by decide
  refine ⟨nw, by rw [size]; omega, by rw [nw]; right; rw [Fin.le_def, nV, mx]; omega, ?_⟩
  rw [nw, canonMul32_val _ (by rw [nV]; omega), nV, cursor_add_val _ _ (by rw [wordVal (by decide)]; omega),
    wordVal (by decide), size]
  omega

theorem ArrayAt.length_lt {s : Evm.State} {ptr : Word} {es : List Arg}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es)) : es.length < wordModulus := by
  obtain ⟨occ, short⟩ := arr
  have b := occ.bound
  rw [arrayBody_length, Arg.offsets, Arg.listParts_length] at b
  omega

/-- An index with an element is below the array's length word, as `abiArrayGet` compares. -/
theorem ArrayAt.inside {s : Evm.State} {ptr i : Word} {es : List Arg} {e : Arg}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es)) (get : es[i.val]? = some e) :
    i < Evm.calldataload ptr s := by
  rw [arr.facts.1]
  show i.val < (Word.ofNatModulo es.length).val
  rw [wordVal arr.length_lt]
  exact (List.getElem?_eq_some_iff.mp get).1

/-- An index at or past the elements is at or past the length word. -/
theorem ArrayAt.outside {s : Evm.State} {ptr i : Word} {es : List Arg}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es)) (past : es.length ≤ i.val) :
    Evm.calldataload ptr s ≤ i := by
  rw [arr.facts.1]
  show (Word.ofNatModulo es.length).val ≤ i.val
  rw [wordVal arr.length_lt]
  exact past

theorem Arg.holds_uintBytes (n : Word) (elem : TypeSystem.Ty) (bs : Evm.Bytes) (m : Nat → Evm.Byte) (fp : Nat) :
    (Arg.tuple (.pair (.uint n) (.bytesLike elem bs))).Holds m fp ↔ HoldsBytes m fp bs := by
  simp only [Arg.Holds, Arg.alloc, Nat.add_zero, true_and]

/-- `canon_element` at a `(uint256, bytes-like)` element, stated at the read: its value, and memory
holding the bytes at the free pointer. Its statement keeps `Arg.Post` folded, so a caller at a
concrete node never unfolds it. -/
theorem canon_element_uintBytes {read : DecodeRead} {fits : Evm.State → Word → Word → Prop}
    {es : List Arg} {n : Word} {elem : TypeSystem.Ty} {bs : Evm.Bytes} {s : Evm.State} {ptr i : Word}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es))
    (get : es[i.val]? = some (.pair (.uint n) (.bytesLike elem bs)))
    (c : Canon read fits (.tuple (.pair (.uint n) (.bytesLike elem bs)))) (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus) :
    fits s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32)) ∧
      (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).1 =
        .ok (.product (uintValue n) (storageRef Sol.Std.std.memory.id elem (freePtr s))) ∧
      HoldsBytes (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2.memory
        (freePtr s).val bs := by
  obtain ⟨f, r, post⟩ := canon_element arr get c above (by simpa only [Arg.alloc, Nat.zero_add] using room)
    (by simp [Arg.Clean])
  refine ⟨f, by rw [r]; simp only [Arg.value, Arg.ptrAfter], ?_⟩
  exact (Arg.holds_uintBytes n elem bs _ _).1 post.2.2.2

theorem Arg.holds_nested (n z : Word) (elem : TypeSystem.Ty) (bs : Evm.Bytes) (m : Nat → Evm.Byte) (fp : Nat) :
    (Arg.tuple (.pair (.tuple (.pair (.uint n) (.bytesLike elem bs))) (.uint z))).Holds m fp ↔ HoldsBytes m fp bs := by
  simp only [Arg.Holds, Arg.alloc, Nat.add_zero, true_and, and_true]

/-- `canon_element` at a `((uint256, bytes-like), uint256)` element, its head a nested tuple: its value,
and memory holding the bytes at the free pointer. -/
theorem canon_element_nested {read : DecodeRead} {fits : Evm.State → Word → Word → Prop}
    {es : List Arg} {n z : Word} {elem : TypeSystem.Ty} {bs : Evm.Bytes} {s : Evm.State} {ptr i : Word}
    (arr : ArrayAt s.call.calldata ptr (Arg.offsets es) (Arg.tails es))
    (get : es[i.val]? = some (.pair (.tuple (.pair (.uint n) (.bytesLike elem bs))) (.uint z)))
    (c : Canon read fits (.tuple (.pair (.tuple (.pair (.uint n) (.bytesLike elem bs))) (.uint z))))
    (above : 96 ≤ (freePtr s).val)
    (room : (freePtr s).val + (32 + 32 * Evm.StringMemory.slots bs) < wordModulus) :
    fits s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32)) ∧
      (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).1 =
        .ok (.product (.product (uintValue n) (storageRef Sol.Std.std.memory.id elem (freePtr s))) (uintValue z)) ∧
      HoldsBytes (read s (ptr.add (Word.ofNatModulo 32)) (i.mul (Word.ofNatModulo 32))).2.memory
        (freePtr s).val bs := by
  obtain ⟨f, r, post⟩ := canon_element arr get c above
    (by simpa only [Arg.alloc, Nat.zero_add, Nat.add_zero] using room) (by simp [Arg.Clean])
  refine ⟨f, by rw [r]; simp only [Arg.value, Arg.ptrAfter], ?_⟩
  exact (Arg.holds_nested n z elem bs _ _).1 post.2.2.2

/-! Room for a dynamic row's decoding and output at every permitted entry pointer. -/

theorem entry_above (s : Evm.State) : 96 ≤ (freePtr (entryMemory s)).val := by
  rw [entryMemory_freePtr]
  exact entryPtr_above s

theorem entry_room_lt {a : Arg} (s : Evm.State) (room : entryPtrMax + a.alloc < wordModulus) :
    (freePtr (entryMemory s)).val + a.alloc < wordModulus := by
  rw [entryMemory_freePtr]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (entryPtr_upper s) a.alloc) room

theorem entry_room {a : Arg} (s : Evm.State) {size : Nat} (pos : 0 < size)
    (room : entryPtrMax + a.alloc + size ≤ wordModulus) : (freePtr (entryMemory s)).val + a.alloc < wordModulus :=
  entry_room_lt s (by unfold wordModulus at room ⊢; omega)

theorem entry_space {a : Arg} {s c post : Evm.State} {size : Nat}
    (fp : (freePtr c).val = (freePtr (entryMemory s)).val + a.alloc) (same : freePtr post = freePtr c)
    (room : entryPtrMax + a.alloc + size ≤ wordModulus) : OutputSpace size post := by
  unfold OutputSpace
  rw [same, fp, entryMemory_freePtr]
  have lo := entryPtr_lower s
  have hi := entryPtr_upper s
  unfold wordModulus at room ⊢
  omega

end Solcore.Prove.StdLaws
