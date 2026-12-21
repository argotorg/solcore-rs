import Solcore.Evm.Operations

/-! Memory operations used by source string literals. Every store runs against
the state left by the preceding opcode, including when a later store halts. -/

set_option autoImplicit false
namespace Solcore.Evm.StringMemory
open Solcore.Core (Word wordModulus)
open Solcore.Core.Word (ofNatModulo)

/-- Number of payload words after right padding. -/
def slots (bs : Bytes) : Nat := (bs.length + 31) / 32

private def chunks : Nat → Bytes → List Word
  | 0, _ => []
  | n + 1, bs => wordOfBytes (bs.take 32) :: chunks n (bs.drop 32)

def payloadWords (bs : Bytes) : List Word :=
  chunks (slots bs) (bs.rightpad (32 * slots bs) 0)

private def afterStore (result : Result) (next : State → Result) : Result :=
  match result with
  | .next none s => next s
  | other => other

private def storeWords (p : Word) (words : List Word) (s : State) : Result :=
  match words with
  | [] => .next none s
  | word :: rest => afterStore (mstore p word s) fun t =>
      storeWords (add p (ofNatModulo 32) t) rest t

def allocWord (bs : Bytes) (s : State) : Result :=
  match mload (ofNatModulo 64) s with
  | .next (some p) t =>
    afterStore (storeWords p (ofNatModulo bs.length :: payloadWords bs) t) fun u =>
    afterStore (mstore (ofNatModulo 64) (add p (ofNatModulo (32 * (1 + slots bs))) u) u)
      fun v => .next (some p) v
  | other => other

/-- Reverting writes at least one full word, including for the empty message. -/
def revertExtent (bs : Bytes) : Nat := 32 * max 1 (slots bs)

def revertState (bs : Bytes) (s : State) : State :=
  {s with memory := writeBytes s.memory 0 (bs.rightpad (revertExtent bs) 0)
          memorySize := expandedSize s.memorySize (revertExtent bs)}

/-- Run the consecutive word stores at zero, then revert with the unpadded length. -/
def revertBytes? (bs : Bytes) (s : State) : Option Result :=
  if bs.length < wordModulus then
    let ws := chunks (max 1 (slots bs)) (bs.rightpad (revertExtent bs) 0)
    some (afterStore (storeWords (ofNatModulo 0) ws s)
      fun t => revert (ofNatModulo 0) (ofNatModulo bs.length) t)
  else none

theorem wordChunkRoundtrip (bs : Bytes) (width : bs.length = 32) :
    wordBytes (wordOfBytes bs) = bs := by
  let bytes : ByteArray := ⟨bs.toArray⟩
  have size : bytes.size = 32 := by simpa [bytes, ByteArray.size] using width
  have decoded : ∃ w, ContractRuntime.decodeWordBytesBE? bytes = some w := by
    unfold ContractRuntime.decodeWordBytesBE? ContractRuntime.RuntimeScalar.Internal.wordDigitsOfBytes?
    simp [size]
  obtain ⟨w, h⟩ := decoded
  have encoded := ContractRuntime.encodeWordBytesBE_of_decodeWordBytesBE?_eq_some bytes w h
  change (ContractRuntime.encodeWordBytesBE ((ContractRuntime.decodeWordBytesBE? bytes).getD _)).data.toList = bs
  rw [h]
  simpa [bytes] using congrArg (fun a : ByteArray => a.data.toList) encoded

private theorem chunks_length (n : Nat) (bs : Bytes) : (chunks n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

@[simp] theorem payloadWords_length (bs : Bytes) : (payloadWords bs).length = slots bs :=
  chunks_length _ _

private theorem chunks_encode (n : Nat) (bs : Bytes) (width : bs.length = 32 * n) :
    (chunks n bs).flatMap wordBytes = bs := by
  induction n generalizing bs with
  | zero => simpa [chunks] using (List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)).symm
  | succ n ih =>
    have head : (bs.take 32).length = 32 := by rw [List.length_take]; omega
    have tail : (bs.drop 32).length = 32 * n := by rw [List.length_drop]; omega
    simpa only [chunks, List.flatMap_cons, wordChunkRoundtrip _ head, ih _ tail] using
      (List.take_append_drop 32 bs)

theorem payloadEncoding (bs : Bytes) :
    (payloadWords bs).flatMap wordBytes = bs.rightpad (32 * slots bs) 0 := by
  apply chunks_encode
  simp [List.rightpad, slots]
  omega

/-- All fields other than memory contents and the active size are preserved. -/
def MemoryFrame (s t : State) : Prop :=
  t = {s with memory := t.memory, memorySize := t.memorySize}

private theorem writeBytes_append (m : Nat → Byte) (base : Nat) (head tail : Bytes) :
    writeBytes (writeBytes m base head) (base + head.length) tail =
      writeBytes m base (head ++ tail) := by
  funext i
  by_cases h : i < base
  · simp [writeBytes, show ¬ base ≤ i by omega, show ¬ base + head.length ≤ i by omega]
  by_cases mid : i < base + head.length
  · simp [writeBytes, show base ≤ i by omega, mid, show ¬ base + head.length ≤ i by omega,
      show i < base + (head.length + tail.length) by omega,
      List.getElem_append_left (show i - base < head.length by omega)]
  by_cases last : i < base + head.length + tail.length
  · simp [writeBytes, show base ≤ i by omega, show base + head.length ≤ i by omega, last,
      show i < base + (head.length + tail.length) by omega,
      List.getElem_append_right (show head.length ≤ i - base by omega), Nat.sub_add_eq]
  · simp [writeBytes, mid, last, show ¬ i < base + (head.length + tail.length) by omega]

private theorem bump (p : Word) (n : Nat) (s : State) (hn : n < wordModulus) :
    add p (ofNatModulo n) s = ofNatModulo (p.val + n) := by
  apply Fin.ext
  change (p.val + n % wordModulus) % wordModulus = _
  rw [Nat.mod_eq_of_lt hn]
  rfl

private theorem atAddr {p : Nat} (small : p < wordModulus) :
    (ofNatModulo p).val = p := Nat.mod_eq_of_lt small

private theorem store_ok (s : State) (p value : Word) (fits : p.val + 32 ≤ wordModulus) :
    mstore p value s = .next none
      {s with memory := writeWord s.memory p.val value, memorySize := expandedSize s.memorySize (p.val + 32)} := by
  simp [mstore, withMemory, fits]

private theorem expand_up (old lo hi : Nat) (h : lo ≤ hi) :
    expandedSize (expandedSize old lo) hi = expandedSize old hi := by
  unfold expandedSize
  omega

private theorem expand_down (old lo hi : Nat) (h : lo ≤ hi) :
    expandedSize (expandedSize old hi) lo = expandedSize old hi := by
  unfold expandedSize
  omega

private theorem stores_ok (ws : List Word) (p : Word) (s : State)
    (fits : p.val + 32 * ws.length ≤ wordModulus) :
    storeWords p ws s = .next none {s with
      memory := writeBytes s.memory p.val (ws.flatMap wordBytes)
      memorySize := if ws.isEmpty then s.memorySize else expandedSize s.memorySize (p.val + 32 * ws.length)} := by
  induction ws generalizing p s with
  | nil => simp [storeWords]
  | cons w ws ih =>
    simp only [List.length_cons] at fits
    rw [storeWords, store_ok s p w (by omega)]
    simp only [afterStore]
    rw [bump _ 32 _ (by decide)]
    by_cases last : ws = []
    · subst ws; simp [storeWords, writeWord]
    have remaining : 0 < ws.length := List.length_pos_iff.mpr last
    have addr : (ofNatModulo (p.val + 32)).val = p.val + 32 := atAddr (by omega)
    rw [ih _ _ (by rw [addr]; omega)]
    simp only [addr, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons,
      List.flatMap_cons, writeWord]
    rw [show p.val + 32 = p.val + (wordBytes w).length by simp, writeBytes_append]
    cases ws with
    | nil => simp
    | cons a rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons, wordBytes_length]
      rw [show p.val + 32 + 32 * (rest.length + 1) = p.val + 32 * (rest.length + 1 + 1) by omega,
        expand_up _ _ _ (by omega)]


private theorem padded_length (bs : Bytes) : (bs.rightpad (32 * slots bs) 0).length = 32 * slots bs := by
  simp [List.rightpad, slots]
  omega

private theorem allocation_state (bs : Bytes) (s : State) (p : Word)
    (found : readWord s.memory 64 = p) (above : 96 ≤ p.val)
    (fits : p.val + 32 * (1 + slots bs) < wordModulus) :
    allocWord bs s = .next (some p) {s with
      memory := writeWord (writeBytes (writeWord s.memory p.val (ofNatModulo bs.length))
        (p.val + 32) (bs.rightpad (32 * slots bs) 0)) 64 (ofNatModulo (p.val + 32 * (1 + slots bs)))
      memorySize := expandedSize s.memorySize (p.val + 32 * (1 + slots bs))} := by
  have load : mload (ofNatModulo 64) s = .next (some p) {s with memorySize := expandedSize s.memorySize 96} := by
    simp [mload, withMemory, show (ofNatModulo 64).val = 64 by decide, found,
      show 96 ≤ wordModulus by decide]
  simp only [allocWord, load]
  rw [stores_ok (ofNatModulo bs.length :: payloadWords bs) p _ (by simp only [List.length_cons, payloadWords_length]; omega)]
  simp only [afterStore, List.flatMap_cons, payloadEncoding, List.isEmpty_cons, Bool.false_eq_true,
    ite_false, List.length_cons, payloadWords_length]
  rw [bump _ _ _ (by omega), store_ok _ (ofNatModulo 64) _ (by decide)]
  simp only [show (ofNatModulo 64).val = 64 by decide, Nat.reduceAdd]
  rw [← writeBytes_append, wordBytes_length, Nat.add_comm (slots bs) 1,
    expand_up s.memorySize 96 (p.val + 32 * (1 + slots bs)) (by omega),
    expand_down s.memorySize 96 (p.val + 32 * (1 + slots bs)) (by omega)]
  rfl

private theorem writeBytes_outside (m : Nat → Byte) (base i : Nat) (data : Bytes)
    (outside : i < base ∨ base + data.length ≤ i) : writeBytes m base data i = m i := by
  simp [writeBytes, show ¬ (base ≤ i ∧ i < base + data.length) by omega]

theorem allocationLayout (bs : Bytes) (s : State) (p : Word)
    (found : readWord s.memory 64 = p) (above : 96 ≤ p.val)
    (fits : p.val + 32 * (1 + slots bs) < wordModulus) :
    ∃ t, allocWord bs s = .next (some p) t ∧
      readWord t.memory p.val = ofNatModulo bs.length ∧
      readBytes t.memory (p.val + 32) (32 * slots bs) = bs.rightpad (32 * slots bs) 0 ∧
      readWord t.memory 64 = ofNatModulo (p.val + 32 * (1 + slots bs)) ∧
      t.memorySize = expandedSize s.memorySize (p.val + 32 * (1 + slots bs)) ∧ MemoryFrame s t ∧
      ∀ i, (i < 64 ∨ 96 ≤ i) → (i < p.val ∨ p.val + 32 * (1 + slots bs) ≤ i) →
        t.memory i = s.memory i := by
  refine ⟨_, allocation_state bs s p found above fits, ?_, ?_, readWord_writeWord .., rfl, rfl, ?_⟩
  · rw [readWord_writeWord_disjoint _ _ _ _ (.inr above),
      readWord_writeBytes_disjoint _ _ _ _ (.inl (Nat.le_refl _)), readWord_writeWord]
  · rw [readBytes_writeWord_disjoint _ _ _ _ _ (.inr (by omega))]
    simpa only [padded_length] using readBytes_writeBytes _ (p.val + 32) (bs.rightpad (32 * slots bs) 0)
  · intro i ptr region
    dsimp only
    unfold writeWord
    rw [writeBytes_outside _ 64 i (wordBytes _) (by simpa only [wordBytes_length] using ptr),
      writeBytes_outside _ (p.val + 32) i (bs.rightpad (32 * slots bs) 0) (by rw [padded_length]; omega),
      writeBytes_outside _ p.val i (wordBytes _) (by rw [wordBytes_length]; omega)]

/-- If the allocator points beyond active memory, every payload byte lies
beyond the old extent. Old active bytes outside the free-pointer slot survive. -/
theorem allocationFresh (bs : Bytes) (s : State) (p : Word)
    (found : readWord s.memory 64 = p) (above : 96 ≤ p.val)
    (fresh : s.memorySize ≤ p.val) (fits : p.val + 32 * (1 + slots bs) < wordModulus) :
    ∃ t, allocWord bs s = .next (some p) t ∧
      (∀ i, p.val ≤ i → s.memorySize ≤ i) ∧
      ∀ i, i < s.memorySize → (i < 64 ∨ 96 ≤ i) → t.memory i = s.memory i := by
  obtain ⟨t, done, _, _, _, _, _, outside⟩ := allocationLayout bs s p found above fits
  exact ⟨t, done, fun _ atOrAbove => Nat.le_trans fresh atOrAbove,
    fun i active ptr => outside i ptr (.inl (Nat.lt_of_lt_of_le active fresh))⟩

private theorem length_le_revertExtent (bs : Bytes) : bs.length ≤ revertExtent bs := by
  unfold revertExtent slots
  omega

private theorem padded_revert_length (bs : Bytes) :
    (bs.rightpad (revertExtent bs) 0).length = revertExtent bs := by
  simp [List.rightpad, length_le_revertExtent bs]

theorem revertBytes?_eq (bs : Bytes) (s : State) (fits : bs.length < wordModulus) :
    revertBytes? bs s = some (.halt (.revert bs) (revertState bs s)) := by
  let count := max 1 (slots bs)
  let padded := bs.rightpad (revertExtent bs) 0
  let ws := chunks count padded
  have width : padded.length = 32 * count := padded_revert_length bs
  have encoded : ws.flatMap wordBytes = padded := chunks_encode count padded width
  have len : ws.length = count := chunks_length count padded
  have nonempty : ws.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    simp [empty, count] at len
    omega
  have fitsStores : 32 * count ≤ wordModulus := by
    dsimp only [count, slots, wordModulus] at fits ⊢
    omega
  have read : readBytes (writeBytes s.memory 0 padded) 0 bs.length = bs := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [readBytes, writeBytes, padded, List.rightpad, show i < bs.length + (revertExtent bs - bs.length) by omega,
        List.getElem_append_left hi]
  have start : (ofNatModulo 0).val = 0 := by decide
  rw [revertBytes?, ite_eq_left fits]
  change some (afterStore (storeWords (ofNatModulo 0) ws s) _) = _
  rw [stores_ok ws _ _ (by simpa only [start, Nat.zero_add, len] using fitsStores)]
  simp only [len, nonempty, Bool.false_eq_true, ite_false, start, Nat.zero_add, encoded, afterStore,
    revert, withMemory, atAddr fits]
  by_cases empty : bs.length = 0
  · simp only [ite_eq_left empty, read]; rfl
  · simp only [ite_eq_right empty, ite_eq_left (Nat.le_of_lt fits), read,
      expand_down s.memorySize bs.length (32 * count) (length_le_revertExtent bs)]
    rfl

theorem revertLayout (bs : Bytes) (s : State) (representable : bs.length < wordModulus) :
    ∃ t, revertBytes? bs s = some (.halt (.revert bs) t) ∧
      readBytes t.memory 0 (revertExtent bs) = bs.rightpad (revertExtent bs) 0 ∧
      t.memorySize = expandedSize s.memorySize (revertExtent bs) ∧ MemoryFrame s t ∧
      ∀ i, revertExtent bs ≤ i → t.memory i = s.memory i := by
  refine ⟨_, revertBytes?_eq bs s representable, ?_, rfl, rfl, ?_⟩
  · simpa only [revertState, padded_revert_length] using readBytes_writeBytes s.memory 0 (bs.rightpad (revertExtent bs) 0)
  · intro i outside
    exact writeBytes_outside _ _ _ _ (.inr (by simpa only [Nat.zero_add, padded_revert_length] using outside))

/-- Each scratch word decodes its 32-byte slice of the right-padded message. -/
theorem revertWord (bs : Bytes) (s : State) (i : Nat) (within : i < max 1 (slots bs)) :
    readWord (revertState bs s).memory (32 * i) =
      wordOfBytes (((bs.rightpad (revertExtent bs) 0).drop (32 * i)).take 32) := by
  have room : 32 * i + 32 ≤ revertExtent bs := by unfold revertExtent; omega
  apply congrArg wordOfBytes
  apply List.ext_getElem
  · simp; omega
  · intro j hj _
    have offset : j < 32 := by simpa using hj
    have inside : 32 * i + j < (bs.rightpad (revertExtent bs) 0).length := by rw [padded_revert_length]; omega
    simp [List.rightpad] at inside
    simp [revertState, readBytes, writeBytes, inside]

end Solcore.Evm.StringMemory
