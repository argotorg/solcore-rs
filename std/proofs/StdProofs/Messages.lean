import StdProofs.Strings
import StdProofs.ABI.MemoryGuard
import StdProofs.ABI.Compose
import StdProofs.MessageReverts

/-! `Error` messages from strings in a run. `Str<Error>.fromString` writes its message at the free
pointer while a method runs, on the success path too, as `stringAllocation`. A run keeps that
allocation folded and on top: storage writes and mapping hashes move below it. Above an
allocation, the kernel compared whole states for Values' `rfl` laws and took minutes.

A method states `[FreeMemory s n]` on its initial state `s`; instance search on `Allocated` then
places each later free pointer, and `errorFromString_free` and the `hashMemory` laws below find
their premises from it. When a `require` fails, instance search on `Message` places the message
on top, and `requireFalse_message_law` finds `HoldsString` from it. -/

namespace Solcore.Prove.StdLaws
open SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation)
open Evm.StringMemory (slots)

/-- A method's premise on its initial state: the free pointer is at least 96, and `n` more
bytes above it fit below `2^256`. Each message of at most 32 bytes takes 64 of them. -/
class FreeMemory (s : Evm.State) (n : outParam Nat) : Prop where
  above : 96 ≤ (freePtr s).val
  fits : (freePtr s).val + n < Core.wordModulus

/-- Room for a method's messages at every permitted entry pointer. -/
theorem entry_free (s : Evm.State) {n : Nat} (room : entryPtrMax + n < Core.wordModulus) :
    FreeMemory (entryMemory s) n := by
  constructor <;> rw [entryMemory_freePtr]
  · exact entryPtr_above s
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (entryPtr_upper s) n) room

/-- `s`'s free pointer is `c` bytes above `t`'s. A run finds `t` and `c` by instance search. -/
class Allocated (s : Evm.State) (t : outParam Evm.State) (c : outParam Nat) : Prop where
  ptr : freePtr s = Word.ofNatModulo ((freePtr t).val + c)

/-! Word arithmetic stays over variables: the kernel never evaluates a free pointer. -/

private theorem word_plus_zero (w : Word) : w = Word.ofNatModulo (w.val + 0) :=
  Fin.ext (Nat.mod_eq_of_lt w.isLt).symm

/-- A pointer `c` bytes above `f`, then `k` more, is `c + k` above `f`. A run's later free pointers
stay in this flat form, so `Allocated`, `Message` and the `hashMemory` laws place every message. -/
@[solcore_eval] theorem ofNatModulo_add_add (f : Word) (c k : Nat) :
    Word.ofNatModulo ((Word.ofNatModulo (f.val + c)).val + k) = Word.ofNatModulo (f.val + (c + k)) := by
  apply Fin.ext
  show ((f.val + c) % Core.wordModulus + k) % Core.wordModulus = (f.val + (c + k)) % Core.wordModulus
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem word_room (w f : Word) (c n k : Nat) (ptr : w = Word.ofNatModulo (f.val + c))
    (above : 96 ≤ f.val) (fits : f.val + n < Core.wordModulus) (room : c + k ≤ n) :
    96 ≤ w.val ∧ w.val + k < Core.wordModulus := by
  subst ptr
  have exact : (Word.ofNatModulo (f.val + c)).val = f.val + c := Nat.mod_eq_of_lt (by omega)
  rw [exact]
  omega

/-- The output fits in the space left after the method's allocations. -/
theorem OutputSpace.of_allocated {s t : Evm.State} {c n size : Nat}
    [at_ : Allocated s t c] [free : FreeMemory t n] (room : c + size ≤ n) : OutputSpace size s :=
  have fit := word_room _ _ c n _ at_.ptr free.above free.fits room
  ⟨fit.1, Nat.le_of_lt fit.2⟩

/-- At entry the guard supplies room for both the messages and the output. -/
theorem OutputSpace.of_entry_allocated {s post : Evm.State} {c size : Nat}
    [at_ : Allocated post (entryMemory s) c] (room : entryPtrMax + c + size < Core.wordModulus) :
    OutputSpace size post := by
  rw [Nat.add_assoc] at room
  exact OutputSpace.of_allocated (at_ := at_) (free := entry_free s room) (Nat.le_refl _)

private theorem word_low (f : Word) (c n : Nat) (above : 96 ≤ f.val) (fits : f.val + n < Core.wordModulus)
    (room : c ≤ n) : 64 ≤ (Word.ofNatModulo (f.val + c)).val := by
  have exact : (Word.ofNatModulo (f.val + c)).val = f.val + c := Nat.mod_eq_of_lt (by omega)
  rw [exact]
  omega

/-! What a run reads and writes after an allocation. -/

@[solcore_eval] theorem freePtr_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    freePtr (stringAllocation bs ptr s) = Word.ofNatModulo (ptr.val + 32 * (1 + slots bs)) :=
  Evm.readWord_writeWord ..

/-- `freePtr_sstore` with a proof term, so that the kernel does not unfold the state. -/
@[solcore_eval] theorem freePtr_sstore_eq (k v : Word) (s : Evm.State) :
    freePtr (Evm.sstore k v s) = freePtr s :=
  (freePtr_sstore k v s).trans rfl

attribute [solcore_eval] freePtr_hashMemory

@[solcore_eval] theorem storage_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    (stringAllocation bs ptr s).storage = s.storage :=
  (rfl : (stringAllocation bs ptr s).storage = s.storage).trans rfl
@[solcore_eval] theorem logs_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    (stringAllocation bs ptr s).logs = s.logs :=
  (rfl : (stringAllocation bs ptr s).logs = s.logs).trans rfl
@[solcore_eval] theorem call_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    (stringAllocation bs ptr s).call = s.call :=
  (rfl : (stringAllocation bs ptr s).call = s.call).trans rfl
@[solcore_eval] theorem caller_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    Evm.caller (stringAllocation bs ptr s) = Evm.caller s :=
  (rfl : Evm.caller (stringAllocation bs ptr s) = Evm.caller s).trans rfl

/-- A storage write commutes with an allocation, which writes memory only. -/
@[solcore_eval] theorem sstore_stringAllocation (k v : Word) (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    Evm.sstore k v (stringAllocation bs ptr s) = stringAllocation bs ptr (Evm.sstore k v s) :=
  (rfl : Evm.sstore k v (stringAllocation bs ptr s) = stringAllocation bs ptr (Evm.sstore k v s)).trans rfl

private theorem writeBytes_swap (m : Nat → Evm.Byte) (o₁ o₂ : Nat) (d₁ d₂ : Evm.Bytes)
    (apart : o₁ + d₁.length ≤ o₂ ∨ o₂ + d₂.length ≤ o₁) :
    Evm.writeBytes (Evm.writeBytes m o₁ d₁) o₂ d₂ = Evm.writeBytes (Evm.writeBytes m o₂ d₂) o₁ d₁ := by
  funext i
  by_cases one : o₁ ≤ i ∧ i < o₁ + d₁.length <;> by_cases two : o₂ ≤ i ∧ i < o₂ + d₂.length <;>
    simp only [Evm.writeBytes, one, two, and_self, dite_true, dite_false] <;> omega

/-- A mapping hash writes the scratch words 0 and 32, apart from a message at 64 or above. -/
theorem hashMemory_stringAllocation (a b : Word) (bs : Evm.Bytes) (ptr : Word) (s : Evm.State)
    (low : 64 ≤ ptr.val) :
    hashMemory a b (stringAllocation bs ptr s) = stringAllocation bs ptr (hashMemory a b s) := by
  simp only [hashMemory, stringAllocation, Evm.writeWord]
  congr 1
  · rw [writeBytes_swap _ 64 0 _ _ (by simp),
      writeBytes_swap _ (ptr.val + 32) 0 _ _ (by simp),
      writeBytes_swap _ ptr.val 0 _ _ (by simp; omega),
      writeBytes_swap _ 64 32 _ _ (by simp),
      writeBytes_swap _ (ptr.val + 32) 32 _ _ (by simp; omega),
      writeBytes_swap _ ptr.val 32 _ _ (by simp; omega)]
  · simp only [Evm.expandedSize]
    rw [Nat.max_assoc, Nat.max_comm _ 64, ← Nat.max_assoc]

/-- The run's form of `hashMemory_stringAllocation` for a method's first message. -/
@[solcore_eval] theorem hashMemory_message {n : Nat} (a b : Word) (bs : Evm.Bytes) (t s : Evm.State)
    [free : FreeMemory t n] :
    hashMemory a b (stringAllocation bs (freePtr t) s) = stringAllocation bs (freePtr t) (hashMemory a b s) :=
  hashMemory_stringAllocation a b bs _ s (Nat.le_trans (by decide) free.above)

/-- The run's form of `hashMemory_stringAllocation` for a later message. -/
@[solcore_eval] theorem hashMemory_nextMessage {n : Nat} (a b : Word) (bs : Evm.Bytes) (t s : Evm.State)
    (c : Nat) [free : FreeMemory t n] (room : c ≤ n) :
    hashMemory a b (stringAllocation bs (Word.ofNatModulo ((freePtr t).val + c)) s) =
      stringAllocation bs (Word.ofNatModulo ((freePtr t).val + c)) (hashMemory a b s) :=
  hashMemory_stringAllocation a b bs _ s (word_low _ c n free.above free.fits room)

instance (priority := low) Allocated.self (s : Evm.State) : Allocated s s 0 :=
  ⟨word_plus_zero (freePtr s)⟩

instance Allocated.hashMemory {s t : Evm.State} {c : Nat} [at_ : Allocated s t c] (a b : Word) :
    Allocated (hashMemory a b s) t c :=
  ⟨(freePtr_hashMemory a b s).trans at_.ptr⟩

instance Allocated.sstore {s t : Evm.State} {c : Nat} [at_ : Allocated s t c] (k v : Word) :
    Allocated (Evm.sstore k v s) t c :=
  ⟨(freePtr_sstore_eq k v s).trans at_.ptr⟩

instance Allocated.message (bs : Evm.Bytes) (t s : Evm.State) :
    Allocated (stringAllocation bs (freePtr t) s) t (32 * (1 + slots bs)) :=
  ⟨freePtr_stringAllocation ..⟩

instance Allocated.nextMessage (bs : Evm.Bytes) (t s : Evm.State) (c : Nat) :
    Allocated (stringAllocation bs (Word.ofNatModulo ((freePtr t).val + c)) s) t (c + 32 * (1 + slots bs)) :=
  ⟨(freePtr_stringAllocation ..).trans (ofNatModulo_add_add _ c _)⟩

/-! A message on top of a run's state, for the reverts. -/

/-- An allocation's memory does not read the word at 64, which it overwrites. -/
private theorem stringAllocation_memory (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    (stringAllocation bs ptr s).memory =
      (stringAllocation bs ptr { s with memory := Evm.writeWord s.memory 64 ptr }).memory := by
  funext i
  simp only [stringAllocation, Evm.writeWord, Evm.writeBytes, Evm.wordBytes_length]
  by_cases word : 64 ≤ i ∧ i < 64 + 32
  · simp only [word, and_self, dite_true]
  · simp only [word, dite_false]

/-- An allocation of `bs` at `ptr` holds `bs` there, whatever `s`'s free pointer. -/
theorem holdsString_allocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 32 * (1 + slots bs) < Core.wordModulus) :
    HoldsString (stringAllocation bs ptr s).memory ptr bs := by
  rw [stringAllocation_memory bs ptr s]
  exact holdsString_stringAllocation bs _ ptr (Evm.readWord_writeWord ..) above fits

/-- `s` is `bs`'s allocation at `ptr`, `c` bytes above `t`'s free pointer. A run finds `bs`, `t`
and `c` by instance search, from the pointer's form. -/
class Message (s : Evm.State) (ptr : Word) (bs : outParam Evm.Bytes) (t : outParam Evm.State)
    (c : outParam Nat) : Prop where
  top : ∃ rest, s = stringAllocation bs ptr rest
  placed : ptr = Word.ofNatModulo ((freePtr t).val + c)

instance Message.first (bs : Evm.Bytes) (t rest : Evm.State) :
    Message (stringAllocation bs (freePtr t) rest) (freePtr t) bs t 0 :=
  ⟨⟨rest, rfl⟩, word_plus_zero _⟩

instance Message.next (bs : Evm.Bytes) (t rest : Evm.State) (c : Nat) :
    Message (stringAllocation bs (Word.ofNatModulo ((freePtr t).val + c)) rest)
      (Word.ofNatModulo ((freePtr t).val + c)) bs t c :=
  ⟨⟨rest, rfl⟩, rfl⟩

/-- Memory holds a message that instance search places above a state with `FreeMemory`. -/
theorem holdsString_message {s : Evm.State} {ptr : Word} {bs : Evm.Bytes} {t : Evm.State} {c n : Nat}
    [m : Message s ptr bs t c] [free : FreeMemory t n] (room : c + 32 * (1 + slots bs) ≤ n) :
    HoldsString s.memory ptr bs := by
  obtain ⟨rest, top⟩ := m.top
  have fit := word_room _ _ c n _ m.placed free.above free.fits room
  subst top
  exact holdsString_allocation bs ptr rest fit.1 fit.2

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `Error` from a string at a state whose free pointer instance search places `c` bytes above
that of a state with `FreeMemory`: the message is written at the free pointer. -/
@[solcore_law] theorem errorFromString_free (bs : Evm.Bytes) (h : Heap) {t : Evm.State} {c n : Nat}
    [at_ : Allocated h.evm t c] [free : FreeMemory t n] (room : c + 32 * (1 + slots bs) ≤ n) :
    CallOutcome (invokeBody p (ErrorFromString.body p) [] [.string bs]) h
      (.ok (errorMsg (freePtr h.evm))) (stringAllocation bs (freePtr h.evm) h.evm) :=
  have fit := word_room _ _ c n _ at_.ptr free.above free.fits room
  errorFromString_law ext bs h fit.1 fit.2

/-- The run's form of `requireFalse_msg_law`, for a message on top of the state. -/
@[solcore_law] theorem requireFalse_msgOnTop_law (ptr : Word) (bs : Evm.Bytes) (h : Heap)
    {t : Evm.State} {c n : Nat} [Message h.evm ptr bs t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots bs) ≤ n) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool false, errorMsg ptr]) h
      (.error (.fault (.halted (.revert bs)))) (messageState ptr bs h.evm) :=
  requireFalse_msg_law ext ptr bs h (holdsString_message room)

/-- The run's form of `revertWithError_msg_law`, for a message on top of the state. -/
@[solcore_law] theorem revertWithError_msgOnTop_law (ptr : Word) (bs : Evm.Bytes) (h : Heap)
    {t : Evm.State} {c n : Nat} [Message h.evm ptr bs t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots bs) ≤ n) :
    CallOutcome (applyFunction p RevertWithError.instantiation [] [errorMsg ptr]) h
      (.error (.fault (.halted (.revert bs)))) (messageState ptr bs h.evm) :=
  revertWithError_msg_law ext ptr bs h (holdsString_message room)

end Solcore.Prove.StdLaws
