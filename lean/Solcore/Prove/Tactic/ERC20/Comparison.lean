import Solcore.Prove.Tactic.ERC20.Path
import Solcore.Prove.Tactic.ERC20.Scalar
import Solcore.Prove.Tactic.Test.Pure

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

def flagWord (b : Bool) : Word := if b then Word.ofNatModulo 1 else Word.zero

@[solcore_eval] theorem toBool_flag (b : Bool) : decide (flagWord b ≠ Word.zero) = b := by
  cases b <;> decide

@[solcore_eval] theorem flag_eq_zero (b : Bool) : decide (flagWord b = Word.zero) = !b := by
  cases b <;> decide

@[solcore_eval] theorem or_flags (a b : Bool) :
    (flagWord a).bitOr (flagWord b) = flagWord (a || b) := by cases a <;> cases b <;> rfl

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)

variable (ops : WordOps p)
include ops

@[solcore_law] theorem eq_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Eq.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a = b))))) h.evm := by
  have run := ops.eq a b h
  change CallOutcome (applyFunction p Eq.instantiation [] [.word a, .word b]) h
    (.ok (.word (flagWord (a == b)))) h.evm at run
  simpa only [Bool.beq_eq_decide_eq] using run

@[solcore_law] theorem gt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Gt.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a > b))))) h.evm := ops.gt a b h

@[solcore_law] theorem or_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Or.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitOr b))) h.evm := ops.bitOr a b h

@[solcore_law] theorem not_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p Not.instantiation [] [.word a]) h
      (.ok (.word a.bitNot)) h.evm := ops.bitNot a h

@[solcore_law] theorem shl_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Shl.instantiation [] [.word a, .word b]) h
      (.ok (.word (b.shiftLeft a))) h.evm := ops.shl a b h

@[solcore_law] theorem sub_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Sub.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.sub b))) h.evm := ops.sub a b h

include ext

@[solcore_law] theorem eqWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p EqWord.instantiation [] [.word a, .word b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run EqWord

@[solcore_law] theorem wordEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordEq.body p) [] [.word a, .word b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run WordEq

@[solcore_law] theorem uintEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintEq.body p) [] [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run UintEq

@[solcore_law] theorem addressEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (AddressEq.body p) [] [addressValue a, addressValue b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run AddressEq

@[solcore_law] theorem gtWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p GtWord.instantiation [] [.word a, .word b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run GtWord

@[solcore_law] theorem wordGt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordGt.body p) WordGt.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run WordGt

@[solcore_law] theorem uintGt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintGt.body p) UintGt.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run UintGt

@[solcore_law] theorem le_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Le.instantiation Le.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≤ b)))) h.evm := by
  solcore_run Le <;> simp [← decide_not, Fin.not_le]

@[solcore_law] theorem ge_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Ge.instantiation Ge.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≥ b)))) h.evm := by
  solcore_run Ge

@[solcore_law] theorem neUint_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p NeUint.instantiation NeUint.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≠ b)))) h.evm := by
  solcore_run NeUint

@[solcore_law] theorem neAddress_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p NeAddress.instantiation NeAddress.evidence [addressValue a, addressValue b]) h
      (.ok (.bool (decide (a ≠ b)))) h.evm := by
  solcore_run NeAddress

end Solcore.Prove.Tactic.ERC20
