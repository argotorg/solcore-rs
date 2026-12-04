import Solcore.Prove.Std.Laws.Opcodes
import Solcore.Evm.OutsideLaws

namespace Solcore.Prove.StdLaws
open SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.opcodes.call.definition as Call

theorem call_step {p : Program} (ext : Sol.Std.program.Extends p)
    (gas target value inOffset inSize outOffset outSize : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.call gas target value inOffset inSize outOffset outSize h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p Call.instantiation []
      [.word gas, .word target, .word value, .word inOffset, .word inSize, .word outOffset, .word outSize]) h
      (.ok (.word flag)) final := by
  have run : Evm.Opcode.call.run [gas, target, value, inOffset, inSize, outOffset, outSize] h.evm =
      .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) Call at 0 [↓run]

/-- The general successful step reads its flag and final state from the EVM call model. -/
@[solcore_law] theorem call_law {p : Program} (ext : Sol.Std.program.Extends p)
    (gas target value i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .call gas target value i n o k).extent ≤ Core.wordModulus) :
    let m := Evm.CallArgs.mk .call gas target value i n o k
    CallOutcome (applyFunction p Call.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h
      (.ok (.word (m.reply h.evm).word)) (m.after h.evm) :=
  call_step ext _ _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

/-- CALL at an admitted question. The outside response determines the result flag,
return buffer, accounts, logs and storage committed to the parent. -/
theorem call_answer {p : Program} (ext : Sol.Std.program.Extends p)
    (gas target value inOffset inSize outOffset outSize : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize).extent ≤ Core.wordModulus)
    (asked : (Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize).question h.evm) = answer) :
    CallOutcome (applyFunction p Call.instantiation []
      [.word gas, .word target, .word value, .word inOffset, .word inSize, .word outOffset, .word outSize]) h
      (.ok (.word answer.word))
      ((Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize).applyReply h.evm answer) := by
  let m := Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize
  have step : Evm.call gas target value inOffset inSize outOffset outSize h.evm =
      .next (some answer.word) (m.applyReply h.evm answer) := by
    change m.run h.evm = _
    rw [m.run_answer h.evm answer valid asked response, Evm.CallArgs.after,
      m.reply_asked h.evm asked, response]
  exact call_step ext _ _ _ _ _ _ _ h _ _ step

end Solcore.Prove.StdLaws
