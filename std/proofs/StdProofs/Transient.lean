import StdProofs.Messages

/-! Transient storage: the wrappers `tload` and `tstore` of `std.opcodes`, and how a run reads and
orders their writes. A run keeps transient writes above storage writes and mapping hashes, and
below a message's allocation, which stays on top as in `Messages`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation)

solcore_prepare Sol.Std.opcodes.tload.definition as Tload
solcore_prepare Sol.Std.opcodes.tstore.definition as Tstore

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem tload_op (k : Word) (h : Heap) :
    CallOutcome (applyFunction p Tload.instantiation [] [.word k]) h
      (.ok (.word (h.evm.transient k))) h.evm := by
  solcore_opcode Tload at 0 [Evm.tload]

@[solcore_law] theorem tstore_op (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Tstore.instantiation [] [.word k, .word v]) h
      (.ok .unit) (Evm.tstore k v h.evm) := by
  solcore_opcode Tstore at 0
end

/-! What a run reads after a transient write. -/

@[solcore_eval] theorem transient_same (k v : Word) (s : Evm.State) :
    (Evm.tstore k v s).transient k = v := Evm.tload_tstore_same k v s

@[solcore_eval] theorem transient_other (k other v : Word) (s : Evm.State) (diff : other ≠ k) :
    (Evm.tstore k v s).transient other = s.transient other :=
  Evm.tload_tstore_other k other v s diff

/-- A later write of the same slot hides the earlier one. -/
@[solcore_eval] theorem tstore_tstore (k v w : Word) (s : Evm.State) :
    Evm.tstore k v (Evm.tstore k w s) = Evm.tstore k v s := by
  simp only [Evm.tstore]
  congr 1
  funext i
  by_cases same : i = k <;> simp [Evm.update, same]

@[solcore_eval] theorem storage_tstore (k v : Word) (s : Evm.State) :
    (Evm.tstore k v s).storage = s.storage := rfl

@[solcore_eval] theorem caller_tstore (k v : Word) (s : Evm.State) :
    Evm.caller (Evm.tstore k v s) = Evm.caller s := rfl

@[solcore_eval] theorem freePtr_tstore (k v : Word) (s : Evm.State) :
    freePtr (Evm.tstore k v s) = freePtr s :=
  (rfl : freePtr (Evm.tstore k v s) = freePtr s).trans rfl

@[solcore_eval] theorem transient_sstore (k v : Word) (s : Evm.State) :
    (Evm.sstore k v s).transient = s.transient := rfl

@[solcore_eval] theorem transient_hashMemory (a b : Word) (s : Evm.State) :
    (hashMemory a b s).transient = s.transient := rfl

@[solcore_eval] theorem transient_stringAllocation (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    (stringAllocation bs ptr s).transient = s.transient :=
  (rfl : (stringAllocation bs ptr s).transient = s.transient).trans rfl

/-! The order of a run's writes: transient writes move above storage writes and mapping hashes,
and below an allocation. -/

@[solcore_eval] theorem sstore_tstore (k v k' v' : Word) (s : Evm.State) :
    Evm.sstore k v (Evm.tstore k' v' s) = Evm.tstore k' v' (Evm.sstore k v s) := rfl

@[solcore_eval] theorem hashMemory_tstore (a b k v : Word) (s : Evm.State) :
    hashMemory a b (Evm.tstore k v s) = Evm.tstore k v (hashMemory a b s) := rfl

@[solcore_eval] theorem tstore_stringAllocation (k v : Word) (bs : Evm.Bytes) (ptr : Word) (s : Evm.State) :
    Evm.tstore k v (stringAllocation bs ptr s) = stringAllocation bs ptr (Evm.tstore k v s) :=
  (rfl : Evm.tstore k v (stringAllocation bs ptr s) = stringAllocation bs ptr (Evm.tstore k v s)).trans rfl

instance Allocated.tstore {s t : Evm.State} {c : Nat} [at_ : Allocated s t c] (k v : Word) :
    Allocated (Evm.tstore k v s) t c :=
  ⟨(freePtr_tstore k v s).trans at_.ptr⟩

end Solcore.Prove.StdLaws
