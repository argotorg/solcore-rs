import StdProofs.Opcodes.Memory
import Solcore.Evm.OutsideLaws

/-! The calls, creates and halts of `std.opcodes` over the EVM's outside model, by `solcore_opcode`.
`gas` reads the outside's gas answer at the cursor and advances it. `call`, `callcode`,
`delegatecall` and `staticcall` give their reply's word and the model's `after`: the reply's bytes
copied to the output range, `returndata`, and the cursor advanced when the call is admitted; an
`_answer` law names the outside's answer at the cursor. `create` and `create2` give the attempt
from the prepared state, the new address or zero; `selfdestruct` halts the frame. The model has no
static flag for the running frame, so `create` and `selfdestruct` in a static frame are not
refused. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.call.definition as Call
solcore_prepare Sol.Std.opcodes.gas.definition as Gas
solcore_prepare Sol.Std.opcodes.staticcall.definition as Staticcall
solcore_prepare Sol.Std.opcodes.callcode.definition as OpCallcode
solcore_prepare Sol.Std.opcodes.delegatecall.definition as OpDelegatecall
solcore_prepare Sol.Std.opcodes.create.definition as OpCreate
solcore_prepare Sol.Std.opcodes.create2.definition as OpCreate2
solcore_prepare Sol.Std.opcodes.selfdestruct.definition as OpSelfdestruct

/-- A state whose outside cursor moved to the next answer. -/
def advanced (s : Evm.State) : Evm.State := { s with outside := s.outside.advance }

/-- The word of a step that continues with one, zero otherwise. -/
def stepWord : Evm.Result → Word
  | .next (some w) _ => w
  | _ => Word.zero

/-- The state of a step that continues, `s` otherwise. -/
def stepState (s : Evm.State) : Evm.Result → Evm.State
  | .next _ t => t
  | _ => s

@[simp, solcore_eval] theorem stepWord_next (w : Word) (t : Evm.State) :
    stepWord (.next (some w) t) = w := rfl

@[simp, solcore_eval] theorem stepState_next (s : Evm.State) (w : Option Word) (t : Evm.State) :
    stepState s (.next w t) = t := rfl

private theorem step_shape (s : Evm.State) {r : Evm.Result} (w : Word) (t : Evm.State)
    (shape : r = .next (some w) t) : r = .next (some (stepWord r)) (stepState s r) := by
  subst shape; rfl

/-- A CREATE attempt past its memory check always continues with a word: the new address, or zero. -/
theorem create_attempt (m : Evm.CreateArgs) (s : Evm.State) :
    m.attempt s = .next (some (stepWord (m.attempt s))) (stepState s (m.attempt s)) := by
  have shape : ∃ w t, m.attempt s = .next (some w) t := by
    unfold Evm.CreateArgs.attempt
    split
    rename_i request _
    cases request with
    | none => exact ⟨_, _, rfl⟩
    | some q =>
      dsimp only
      cases s.outside.createAt s.outside.cursor q with
      | failure data => exact ⟨_, _, rfl⟩
      | success code e =>
        unfold Evm.CreateArgs.complete
        split <;> (try split) <;> exact ⟨_, _, rfl⟩
  obtain ⟨w, t, eq⟩ := shape
  exact step_shape s w t eq

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem gas_op (h : Heap) :
    CallOutcome (applyFunction p Gas.instantiation [] []) h
      (.ok (.word (h.evm.outside.gasAt h.evm.outside.cursor))) (advanced h.evm) := by
  solcore_opcode Gas at 0 [advanced]

theorem call_step (gas target value inOffset inSize outOffset outSize : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.call gas target value inOffset inSize outOffset outSize h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p Call.instantiation []
      [.word gas, .word target, .word value, .word inOffset, .word inSize, .word outOffset, .word outSize]) h
      (.ok (.word flag)) final := by
  have run : Evm.Opcode.call.run [gas, target, value, inOffset, inSize, outOffset, outSize] h.evm =
      .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) Call at 0 [↓run]

/-- The general successful step reads its flag and final state from the EVM call model. -/
@[solcore_law] theorem call_law (gas target value i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .call gas target value i n o k).extent ≤ wordModulus) :
    let m := Evm.CallArgs.mk .call gas target value i n o k
    CallOutcome (applyFunction p Call.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h
      (.ok (.word (m.reply h.evm).word)) (m.after h.evm) :=
  call_step ext _ _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

/-- CALL at an admitted question. The outside response determines the result flag,
return buffer, accounts, logs and storage committed to the parent. -/
theorem call_answer (gas target value inOffset inSize outOffset outSize : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .call gas target value inOffset inSize outOffset outSize).extent ≤ wordModulus)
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

theorem staticcall_step (gas target i n o k : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.staticcall gas target i n o k h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h (.ok (.word flag)) final := by
  have run : Evm.Opcode.staticcall.run [gas, target, i, n, o, k] h.evm = .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) Staticcall at 0 [↓run]

/-- STATICCALL's word is its reply's, and its state the model's `after`: the reply's bytes copied
to the output range, `returndata`, and the cursor advanced when admitted. -/
@[solcore_law] theorem staticcall_law (gas target i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).extent ≤ wordModulus) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).reply h.evm).word))
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).after h.evm) :=
  staticcall_step ext _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

/-- STATICCALL at an admitted question: the outside's answer at the cursor gives its word, the
bytes copied to the output range, `returndata` and the advanced cursor. -/
theorem staticcall_answer (gas target i n o k : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).extent ≤ wordModulus)
    (asked : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).question h.evm) = answer) :
    CallOutcome (applyFunction p Staticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word answer.word)) ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).applyReply h.evm answer) := by
  let m := Evm.CallArgs.mk .staticcall gas target Word.zero i n o k
  have step : Evm.staticcall gas target i n o k h.evm = .next (some answer.word) (m.applyReply h.evm answer) := by
    change m.run h.evm = _
    rw [m.run_answer h.evm answer valid asked response, Evm.CallArgs.after, m.reply_asked h.evm asked, response]
  exact staticcall_step ext _ _ _ _ _ _ h _ _ step

theorem callcode_step (gas target value i n o k : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.callcode gas target value i n o k h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p OpCallcode.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h (.ok (.word flag)) final := by
  have run : Evm.Opcode.callcode.run [gas, target, value, i, n, o, k] h.evm = .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) OpCallcode at 0 [↓run]

/-- CALLCODE's word is its reply's, and its state the model's `after`. -/
@[solcore_law] theorem callcode_law (gas target value i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .callcode gas target value i n o k).extent ≤ wordModulus) :
    CallOutcome (applyFunction p OpCallcode.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h
      (.ok (.word ((Evm.CallArgs.mk .callcode gas target value i n o k).reply h.evm).word))
      ((Evm.CallArgs.mk .callcode gas target value i n o k).after h.evm) :=
  callcode_step ext _ _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

@[solcore_law] theorem callcode_invalid (gas target value i n o k : Word) (h : Heap)
    (invalid : wordModulus < (Evm.CallArgs.mk .callcode gas target value i n o k).extent) :
    CallOutcome (applyFunction p OpCallcode.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.callcode.run [gas, target, value, i, n, o, k] h.evm = .halt .invalid h.evm :=
    Evm.CallArgs.run_invalid _ _ invalid
  solcore_opcode (maxSteps := 240000) OpCallcode at 0 [↓run]

/-- CALLCODE at an admitted question: the outside's answer at the cursor. -/
theorem callcode_answer (gas target value i n o k : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .callcode gas target value i n o k).extent ≤ wordModulus)
    (asked : (Evm.CallArgs.mk .callcode gas target value i n o k).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .callcode gas target value i n o k).question h.evm) = answer) :
    CallOutcome (applyFunction p OpCallcode.instantiation []
      [.word gas, .word target, .word value, .word i, .word n, .word o, .word k]) h
      (.ok (.word answer.word)) ((Evm.CallArgs.mk .callcode gas target value i n o k).applyReply h.evm answer) := by
  let m := Evm.CallArgs.mk .callcode gas target value i n o k
  have step : Evm.callcode gas target value i n o k h.evm = .next (some answer.word) (m.applyReply h.evm answer) := by
    change m.run h.evm = _
    rw [m.run_answer h.evm answer valid asked response, Evm.CallArgs.after, m.reply_asked h.evm asked, response]
  exact callcode_step ext _ _ _ _ _ _ _ h _ _ step

theorem delegatecall_step (gas target i n o k : Word) (h : Heap) (flag : Word) (final : Evm.State)
    (step : Evm.delegatecall gas target i n o k h.evm = .next (some flag) final) :
    CallOutcome (applyFunction p OpDelegatecall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h (.ok (.word flag)) final := by
  have run : Evm.Opcode.delegatecall.run [gas, target, i, n, o, k] h.evm = .next (some flag) final := step
  solcore_opcode (maxSteps := 240000) OpDelegatecall at 0 [↓run]

/-- DELEGATECALL's word is its reply's, and its state the model's `after`. -/
@[solcore_law] theorem delegatecall_law (gas target i n o k : Word) (h : Heap)
    (valid : (Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).extent ≤ wordModulus) :
    CallOutcome (applyFunction p OpDelegatecall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word ((Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).reply h.evm).word))
      ((Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).after h.evm) :=
  delegatecall_step ext _ _ _ _ _ _ h _ _ (Evm.CallArgs.run_valid _ _ valid)

@[solcore_law] theorem delegatecall_invalid (gas target i n o k : Word) (h : Heap)
    (invalid : wordModulus < (Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).extent) :
    CallOutcome (applyFunction p OpDelegatecall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.delegatecall.run [gas, target, i, n, o, k] h.evm = .halt .invalid h.evm :=
    Evm.CallArgs.run_invalid _ _ invalid
  solcore_opcode (maxSteps := 240000) OpDelegatecall at 0 [↓run]

/-- DELEGATECALL at an admitted question: the outside's answer at the cursor. -/
theorem delegatecall_answer (gas target i n o k : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).extent ≤ wordModulus)
    (asked : (Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).question h.evm) = answer) :
    CallOutcome (applyFunction p OpDelegatecall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word answer.word))
      ((Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k).applyReply h.evm answer) := by
  let m := Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k
  have step : Evm.delegatecall gas target i n o k h.evm = .next (some answer.word) (m.applyReply h.evm answer) := by
    change m.run h.evm = _
    rw [m.run_answer h.evm answer valid asked response, Evm.CallArgs.after, m.reply_asked h.evm asked, response]
  exact delegatecall_step ext _ _ _ _ _ _ h _ _ step

theorem create_step (v i n : Word) (h : Heap) (w : Word) (final : Evm.State)
    (step : Evm.create v i n h.evm = .next (some w) final) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.ok (.word w)) final := by
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .next (some w) final := step
  solcore_opcode (maxSteps := 240000) OpCreate at 0 [↓run]

/-- CREATE with at most 49152 bytes of init code in addressable memory: the attempt from the
prepared state gives the new address or zero. `CreateArgs.attempt_asked` and `complete_*` give the
outside's answer. -/
@[solcore_law] theorem create_law (v i n : Word) (h : Heap) (small : n.val ≤ 49152)
    (valid : Evm.rangeEnd i.val n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.ok (.word (stepWord ((Evm.CreateArgs.mk v i n none).attempt ((Evm.CreateArgs.mk v i n none).prepared h.evm)))))
      (stepState ((Evm.CreateArgs.mk v i n none).prepared h.evm)
        ((Evm.CreateArgs.mk v i n none).attempt ((Evm.CreateArgs.mk v i n none).prepared h.evm))) := by
  apply create_step ext
  change (Evm.CreateArgs.mk v i n none).run h.evm = _
  rw [Evm.CreateArgs.run_valid _ _ small valid]
  exact create_attempt _ _

/-- More than 49152 bytes of init code halt. -/
@[solcore_law] theorem create_oversized (v i n : Word) (h : Heap) (large : 49152 < n.val) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, large]
  solcore_opcode (maxSteps := 240000) OpCreate at 0 [↓run]

/-- Init code past addressable memory halts. -/
@[solcore_law] theorem create_invalid (v i n : Word) (h : Heap) (outside : ¬ i.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have nz : n.val ≠ 0 := by have := i.isLt; omega
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, Evm.withMemory, nz, outside]
  solcore_opcode (maxSteps := 240000) OpCreate at 0 [↓run]

theorem create2_step (v i n salt : Word) (h : Heap) (w : Word) (final : Evm.State)
    (step : Evm.create2 v i n salt h.evm = .next (some w) final) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.ok (.word w)) final := by
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .next (some w) final := step
  solcore_opcode (maxSteps := 240000) OpCreate2 at 0 [↓run]

/-- CREATE2, as `create_law` with the salt in the address. -/
@[solcore_law] theorem create2_law (v i n salt : Word) (h : Heap) (small : n.val ≤ 49152)
    (valid : Evm.rangeEnd i.val n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.ok (.word (stepWord ((Evm.CreateArgs.mk v i n (some salt)).attempt
        ((Evm.CreateArgs.mk v i n (some salt)).prepared h.evm)))))
      (stepState ((Evm.CreateArgs.mk v i n (some salt)).prepared h.evm)
        ((Evm.CreateArgs.mk v i n (some salt)).attempt ((Evm.CreateArgs.mk v i n (some salt)).prepared h.evm))) := by
  apply create2_step ext
  change (Evm.CreateArgs.mk v i n (some salt)).run h.evm = _
  rw [Evm.CreateArgs.run_valid _ _ small valid]
  exact create_attempt _ _

@[solcore_law] theorem create2_oversized (v i n salt : Word) (h : Heap) (large : 49152 < n.val) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, large]
  solcore_opcode (maxSteps := 240000) OpCreate2 at 0 [↓run]

@[solcore_law] theorem create2_invalid (v i n salt : Word) (h : Heap) (outside : ¬ i.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have nz : n.val ≠ 0 := by have := i.isLt; omega
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, Evm.withMemory, nz, outside]
  solcore_opcode (maxSteps := 240000) OpCreate2 at 0 [↓run]

/-- SELFDESTRUCT whose balance moves to the beneficiary halts the frame with the new ledger;
an account created in this transaction is also marked for deletion. -/
@[solcore_law] theorem selfdestruct_op (a : Word) (h : Heap) (ledger : Evm.Accounts)
    (paid : h.evm.accounts.transfer? h.evm.self (Evm.address160 a) (h.evm.accounts h.evm.self).balance = some ledger) :
    CallOutcome (applyFunction p OpSelfdestruct.instantiation [] [.word a]) h
      (.error (.fault (.halted (.selfdestruct (Evm.address160 a)))))
      { h.evm with accounts := if (h.evm.accounts h.evm.self).createdThisTransaction then
          Evm.update ledger h.evm.self { ledger h.evm.self with balance := Word.zero, pendingDeletion := true }
        else ledger } := by
  have run : Evm.Opcode.selfdestruct.run [a] h.evm = _ := Evm.selfdestruct_paid h.evm a ledger paid
  solcore_opcode OpSelfdestruct at 0 [↓run]

/-- A transfer the ledger refuses halts with `invalid`. -/
@[solcore_law] theorem selfdestruct_refused (a : Word) (h : Heap)
    (refused : h.evm.accounts.transfer? h.evm.self (Evm.address160 a) (h.evm.accounts h.evm.self).balance = none) :
    CallOutcome (applyFunction p OpSelfdestruct.instantiation [] [.word a]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.selfdestruct.run [a] h.evm = .halt .invalid h.evm := by
    simp [Evm.selfdestruct, Evm.Accounts.destroy?, refused]
  solcore_opcode OpSelfdestruct at 0 [↓run]
end

end Solcore.Prove.StdLaws
