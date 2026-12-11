import StdProofs

/-! Plan T, lane O: a law of each group of `std.opcodes`' wrappers, at arguments a caller writes. -/

namespace Solcore.Prove.StdProofsTest.TOpcodes
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `lt(1, 2)` is one. -/
example (h : Heap) :
    CallOutcome (applyFunction p OpLt.instantiation [] [.word (Word.ofNatModulo 1), .word (Word.ofNatModulo 2)]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm :=
  lt_op ext _ _ h

/-- `timestamp()` reads the block. -/
example (h : Heap) :
    CallOutcome (applyFunction p OpTimestamp.instantiation [] []) h (.ok (.word h.evm.block.timestamp)) h.evm :=
  timestamp_op ext h

/-- `mstore8(0, v)` stores `v`'s low byte at 0 and makes the first word active. -/
example (v : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMstore8.instantiation [] [.word Word.zero, .word v]) h (.ok .unit)
      { h.evm with memory := Evm.update h.evm.memory 0 (UInt8.ofNat v.val),
                   memorySize := max h.evm.memorySize 32 } :=
  mstore8_op ext _ _ h (by decide)

/-- `returndatacopy` past the return data halts. -/
example (h : Heap) (empty : h.evm.returndata = []) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation []
      [.word Word.zero, .word Word.zero, .word (Word.ofNatModulo 32)]) h
      (.error (.fault (.halted .invalid))) h.evm :=
  returndatacopy_past ext _ _ _ h (by simp [empty]; decide)

/-- A DELEGATECALL with empty input and output ranges gives its reply's word. -/
example (gas target : Word) (h : Heap) :
    CallOutcome (applyFunction p OpDelegatecall.instantiation []
      [.word gas, .word target, .word Word.zero, .word Word.zero, .word Word.zero, .word Word.zero]) h
      (.ok (.word ((Evm.CallArgs.mk .delegatecall gas target Word.zero Word.zero Word.zero Word.zero Word.zero).reply
        h.evm).word))
      ((Evm.CallArgs.mk .delegatecall gas target Word.zero Word.zero Word.zero Word.zero Word.zero).after h.evm) :=
  delegatecall_law ext _ _ _ _ _ _ h (by simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.zero : Word).val = 0 from rfl])

/-- A CREATE that the outside does not get to answer, because the frame is too deep, gives zero
and keeps the nonce. -/
example (v : Word) (h : Heap) (deep : 1024 ≤ h.evm.call.depth) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word Word.zero, .word Word.zero]) h
      (.ok (.word Word.zero)) { h.evm with returndata := [] } := by
  have law := create_law ext v Word.zero Word.zero h (by decide) (by decide)
  have prepared : (Evm.CreateArgs.mk v Word.zero Word.zero none).prepared h.evm = h.evm := by
    simp [Evm.CreateArgs.prepared, Evm.rangeEnd, show (Word.zero : Word).val = 0 from rfl]
  have blocked : (Evm.CreateArgs.mk v Word.zero Word.zero none).blocked h.evm = true := by
    simp [Evm.CreateArgs.blocked, deep]
  rw [prepared, Evm.CreateArgs.attempt_unasked _ h.evm h.evm (by simp [Evm.CreateArgs.entry, blocked])] at law
  exact law
end

end Solcore.Prove.StdProofsTest.TOpcodes
