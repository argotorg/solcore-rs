import StdProofs.Strings
import StdProofs.ABI.MemoryGuard

/-! `Error` messages from strings in a run. `Str<Error>.fromString` writes its message at the free
pointer while a method runs, on the success path too, as `stringAllocation`. A run keeps that
allocation folded and on top: storage writes and mapping hashes move below it. Above an
allocation, the kernel compared whole states for Values' `rfl` laws and took minutes.

A method states `[FreeMemory s n]` on its initial state `s`; instance search on `Allocated` then
places each later free pointer, and `errorFromString_free` and the `hashMemory` laws below find
their premises from it. -/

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

/-- `s`'s free pointer is `c` bytes above `t`'s. A run finds `t` and `c` by instance search. -/
class Allocated (s : Evm.State) (t : outParam Evm.State) (c : outParam Nat) : Prop where
  ptr : freePtr s = Word.ofNatModulo ((freePtr t).val + c)

/-! Word arithmetic stays over variables: the kernel never evaluates a free pointer. -/

private theorem word_plus_zero (w : Word) : w = Word.ofNatModulo (w.val + 0) :=
  Fin.ext (Nat.mod_eq_of_lt w.isLt).symm

private theorem word_plus_plus (f : Word) (c k : Nat) :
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
  ⟨(freePtr_stringAllocation ..).trans (word_plus_plus _ c _)⟩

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

end Solcore.Prove.StdLaws
