import StdProofs.Opcodes

/-! The memory of a mapping hash. A mapping's slot for `key` is `keccak256(slot ++ key)`
(`mapSlot`); std writes the two words at memory 0 and 32 and hashes those 64 bytes
(`hashMemory`, `mstore_zero`, `mstore_32`, `keccak_64`). The `solcore_eval` lemmas let a run go
past repeated hashes: the last one overwrites the same 64 bytes, and none touches storage or the
caller. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

def mapSlot (slot key : Word) : Word := Evm.hashBytes (Evm.wordBytes slot ++ Evm.wordBytes key)

def hashMemory (slot key : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord (Evm.writeWord s.memory 0 slot) 32 key,
           memorySize := max s.memorySize 64 }

theorem hash_input (mem : Nat → Evm.Byte) (x y : Word) :
    Evm.readBytes (Evm.writeWord (Evm.writeWord mem 0 x) 32 y) 0 64 =
      Evm.wordBytes x ++ Evm.wordBytes y := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have hi : i < 64 := by simpa using left
    by_cases lo : i < 32
    · rw [List.getElem_append_left (by simpa using lo)]
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, lo, Nat.not_le.mpr lo]
    · have ge := Nat.le_of_not_gt lo
      rw [List.getElem_append_right (by simpa using ge)]
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, ge, hi]

@[solcore_law] theorem mstore_zero {p} (ext : Sol.Std.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word Word.zero, .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 0 v, memorySize := max h.evm.memorySize 32 } := by
  apply OpcodeLaw.mstore ext
  rfl

@[solcore_law] theorem mstore_32 {p} (ext : Sol.Std.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word (Word.ofNatModulo 32), .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 32 v, memorySize := max h.evm.memorySize 64 } := by
  apply OpcodeLaw.mstore ext
  rfl

@[solcore_law] theorem keccak_64 {p} (ext : Sol.Std.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p OpKeccak256.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 64)]) h
      (.ok (.word (Evm.hashBytes (Evm.readBytes h.evm.memory 0 64))))
      { h.evm with memorySize := max h.evm.memorySize 64 } := by
  apply OpcodeLaw.keccak256 ext
  rfl

/-- The last mapping hash overwrites the same 64 bytes as all its predecessors. -/
@[solcore_eval] theorem hashMemory_last (a b c d : Word) (s : Evm.State) :
    hashMemory a b (hashMemory c d s) = hashMemory a b s := by
  have mem : Evm.writeWord (Evm.writeWord (hashMemory c d s).memory 0 a) 32 b =
      Evm.writeWord (Evm.writeWord s.memory 0 a) 32 b := by
    funext i
    by_cases lo : i < 32 <;> by_cases hi : i < 64 <;>
      simp [hashMemory, Evm.writeWord, Evm.writeBytes, Nat.le_of_not_gt, *]
  unfold hashMemory at mem ⊢
  simp only [mem, Nat.max_assoc, Nat.max_self]

@[solcore_eval] theorem hashMemory_sstore (a b k v : Word) (s : Evm.State) :
    hashMemory a b (Evm.sstore k v s) = Evm.sstore k v (hashMemory a b s) := rfl

@[solcore_eval] theorem storage_hashMemory (a b : Word) (s : Evm.State) :
    (hashMemory a b s).storage = s.storage := rfl

@[solcore_eval] theorem caller_hashMemory (a b : Word) (s : Evm.State) :
    Evm.caller (hashMemory a b s) = Evm.caller s := rfl

end Solcore.Prove.StdLaws
