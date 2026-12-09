import Solcore.Evm.StringMemory

/-! The memory a string allocation leaves: its length, its zero-padded payload and the next free
pointer. -/

namespace Solcore.Prove.Tactic
open Evm Evm.StringMemory Core

/-- State after the length, zero-padded payload and next free pointer have been written. -/
def stringAllocation (bs : Bytes) (ptr : Word) (s : State) : State :=
  let width := 32 * slots bs
  let next := ptr.val + 32 * (1 + slots bs)
  let header := writeWord s.memory ptr.val (Word.ofNatModulo bs.length)
  let payload := writeBytes header (ptr.val + 32) (bs.rightpad width 0)
  {s with memory := writeWord payload 64 (Word.ofNatModulo next), memorySize := expandedSize s.memorySize next}

private theorem writeRead (m n : Nat → Byte) (base width i : Nat) :
    writeBytes m base (readBytes n base width) i =
      if base ≤ i ∧ i < base + width then n i else m i := by
  by_cases inside : base ≤ i ∧ i < base + width
  · simp [writeBytes, inside, readBytes, Nat.add_sub_cancel' inside.1]
  · simp [writeBytes, inside]

theorem allocWord_eq_stringAllocation (bs : Bytes) (s : State) (ptr : Word)
    (found : readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 32 * (1 + slots bs) < wordModulus) :
    allocWord bs s = .next (some ptr) (stringAllocation bs ptr s) := by
  obtain ⟨t, step, header, payload, bump, size, frame, outside⟩ := allocationLayout bs s ptr found above fits
  have bytes (i : Nat) : wordBytes (readWord t.memory i) = readBytes t.memory i 32 :=
    wordChunkRoundtrip _ (by simp)
  have mem : (stringAllocation bs ptr s).memory = t.memory := by
    funext i
    simp only [stringAllocation, writeWord, ← header, ← payload, ← bump, bytes, writeRead]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · exact (outside i (by omega) (by omega)).symm
  rw [step]
  congr 1
  calc
    t = {s with memory := t.memory, memorySize := t.memorySize} := frame
    _ = stringAllocation bs ptr s := by rw [← mem, size]; rfl

theorem stringAllocation_reads (bs : Bytes) (s : State) (ptr : Word)
    (found : readWord s.memory 64 = ptr) (above : 96 ≤ ptr.val)
    (fits : ptr.val + 32 * (1 + slots bs) < wordModulus) :
    let mem := (stringAllocation bs ptr s).memory
    readWord mem ptr.val = Word.ofNatModulo bs.length ∧
      readBytes mem (ptr.val + 32) (32 * slots bs) = bs.rightpad (32 * slots bs) 0 ∧
      readWord mem 64 = Word.ofNatModulo (ptr.val + 32 * (1 + slots bs)) := by
  obtain ⟨t, step, header, payload, bump, _⟩ := allocationLayout bs s ptr found above fits
  rw [allocWord_eq_stringAllocation bs s ptr found above fits] at step
  cases step
  exact ⟨header, payload, bump⟩

end Solcore.Prove.Tactic
