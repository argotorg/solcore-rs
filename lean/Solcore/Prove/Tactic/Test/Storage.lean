import Solcore.Prove.Tactic.Test.Fixture

/-! Storage over the fixture: the assembly reads and writes, an impl method that matches its
constructor argument, and a generic function that reaches it through its dictionary. -/
namespace Solcore.Prove.Tactic.Test.Storage
open Fixture SourceSemantics Dynamic Eval
open Core (Word)

section
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem putSlot_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (PutSlot.body p) [] [slotValue k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run PutSlot [nominalWord]

end

section
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem sload_returns (k : Word) (s : Evm.State) :
    Returns p (Sload.body p) [] [.word k] s (.word (s.storage k)) s := by solcore_project Sload

theorem sstore_returns (k v : Word) (s : Evm.State) :
    Returns p (Sstore.body p) [] [.word k, .word v] s .unit (Evm.sstore k v s) := by solcore_project Sstore

theorem putSlot_returns (k v : Word) (s : Evm.State) :
    Returns p (PutSlot.body p) [] [slotValue k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_project PutSlot

-- Run directly on `Returns`: the generic body calls the impl method's registered law.
theorem putAt_returns (k v : Word) (s : Evm.State) :
    Returns p (PutAt.body p) PutAt.evidence [slotValue k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_run PutAt

#solcore_check_axioms sload_law sstore_law putSlot_law sload_returns sstore_returns putSlot_returns
  putAt_returns

/-- A general law of `check`, whose outcome waits for its condition. -/
@[solcore_law] theorem check_law (c : Bool) (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool c, .word msg]) h
      (if c then .ok .unit else .error (.fault (.halted (.revert (Evm.wordBytes msg)))))
      (if c then h.evm else messageState msg h.evm) := by
  cases c
  · exact check_false ext msg h
  · solcore_run Check

end

/-! Four writes at hashed slots, as a mapping's, then a checked read of the first, in one run.
Its kernel check once unfolded the run's pending outcomes and took minutes. -/

solcore_prepare Sol.TestMain.main.slotOf.definition as SlotOf
solcore_prepare Sol.TestMain.main.writes.definition as Writes

/-- The fixture's hashed slot of `k`. -/
def hashedSlot (k : Word) : Word := Evm.hashBytes (Evm.wordBytes k)

theorem hashKey (k : Word) (s : Evm.State) :
    Evm.keccak256 Word.zero (Word.ofNatModulo 32) (messageState k s) =
      .next (some (hashedSlot k)) (messageState k s) := by
  change Evm.Result.next (some (Evm.hashBytes (Evm.readBytes (Evm.writeWord s.memory 0 k) 0 32)))
      { messageState k s with memorySize := max (max s.memorySize 32) 32 } = _
  rw [read_messageState, Nat.max_assoc, Nat.max_self]
  rfl

theorem messageState_sstore (msg k v : Word) (s : Evm.State) :
    messageState msg (Evm.sstore k v s) = Evm.sstore k v (messageState msg s) := rfl

theorem storage_messageState (msg : Word) (s : Evm.State) :
    (messageState msg s).storage = s.storage := rfl

theorem storage_other (k other v : Word) (s : Evm.State) (diff : other ≠ k) :
    (Evm.sstore k v s).storage other = s.storage other :=
  Evm.sload_sstore_other k other v s diff

theorem storage_same (k v : Word) (s : Evm.State) : (Evm.sstore k v s).storage k = v :=
  Evm.sload_sstore_same k v s

section
variable {q : Program} (ext : Sol.TestMain.program.Extends q)
include ext

@[solcore_law] theorem slotOf_law (k : Word) (h : Heap) :
    CallOutcome (applyFunction q SlotOf.instantiation [] [.word k]) h (.ok (.word (hashedSlot k)))
      (messageState k h.evm) := by
  solcore_opcode SlotOf fuel 0 [storeMessage, hashKey]

theorem writes_returns (a b : Word) (s : Evm.State) (b0 : hashedSlot a ≠ hashedSlot b)
    (a1 : hashedSlot a ≠ (hashedSlot a).add (Word.ofNatModulo 1))
    (b1 : hashedSlot a ≠ (hashedSlot b).add (Word.ofNatModulo 1)) :
    Returns q (Writes.body q) [] [.word a, .word b] s (.word (Word.ofNatModulo 1))
      (Evm.sstore ((hashedSlot b).add (Word.ofNatModulo 1)) (Word.ofNatModulo 4)
        (Evm.sstore ((hashedSlot a).add (Word.ofNatModulo 1)) (Word.ofNatModulo 3)
          (Evm.sstore (hashedSlot b) (Word.ofNatModulo 2)
            (Evm.sstore (hashedSlot a) (Word.ofNatModulo 1)
              (messageState a (messageState b (messageState a (messageState b
                (messageState a s))))))))) := by
  have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
  solcore_run Writes [b0, a1, b1, one, storage_other, storage_same, messageState_sstore,
    storage_messageState]

end

#solcore_check_axioms check_law slotOf_law writes_returns

end Solcore.Prove.Tactic.Test.Storage
