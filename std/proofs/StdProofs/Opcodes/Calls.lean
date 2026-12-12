import StdProofs.Opcodes.Memory
import Solcore.Evm.OutsideLaws

/-! The calls, creates and halts of `std.opcodes` over the EVM's outside model, by `solcore_opcode`.
`gas` reads the outside's gas answer at the cursor and advances it. `call`, `callcode`,
`delegatecall` and `staticcall` give their reply's word and the model's `after`: the reply's bytes
copied to the output range, `returndata`, and the cursor advanced when the call is admitted;
`callReply_answer` and `callAfter_answer` name the outside's answer at the cursor. The four are
written once, by the local commands `solcore_call_kind` and `solcore_call_invalid`. `create` and
`create2` give the attempt from the prepared state, the new address or zero, at most
`maxInitcodeSize` bytes of init code; `selfdestruct` halts the frame. The model has no static flag
for the running frame, so `create` and `selfdestruct` in a static frame are not refused. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.call.definition as OpCall
solcore_prepare Sol.Std.opcodes.gas.definition as OpGas
solcore_prepare Sol.Std.opcodes.staticcall.definition as OpStaticcall
solcore_prepare Sol.Std.opcodes.callcode.definition as OpCallcode
solcore_prepare Sol.Std.opcodes.delegatecall.definition as OpDelegatecall
solcore_prepare Sol.Std.opcodes.create.definition as OpCreate
solcore_prepare Sol.Std.opcodes.create2.definition as OpCreate2
solcore_prepare Sol.Std.opcodes.selfdestruct.definition as OpSelfdestruct

/-- The most init code CREATE and CREATE2 take, EIP-3860's 49152 bytes. -/
abbrev maxInitcodeSize : Nat := 49152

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

open Lean Elab Command in
private def suffixed (i : Ident) (s : String) : Ident := mkIdentFrom i (i.getId.appendAfter s)

open Lean Elab Command in
/-- `solcore_call_kind k for Prep (xs…) := m`, in a section with `ext : Sol.Std.program.Extends p`:
the laws of the call wrapper prepared as `Prep`, whose words are `xs` and whose call is `m`.
`k_step` gives its outcome from a step of `Evm.k` that continues with a word; `k_law`, at a valid
extent, the reply's word and the model's `after`. -/
local elab "solcore_call_kind " k:ident " for " prep:ident " (" xs:ident* ")" " := " m:term : command => do
  let ws ← xs.mapM fun x => `(.word $x)
  let (p, ext) := (mkIdent `p, mkIdent `ext)
  let inst := mkIdentFrom prep (prep.getId ++ `instantiation)
  let run := mkIdentFrom k (`Evm.Opcode ++ k.getId ++ `run)
  let op := mkIdentFrom k (`Evm ++ k.getId)
  let step := suffixed k "_step"
  let law := suffixed k "_law"
  elabCommand (← `(theorem $step:ident $[($xs : Word)]* (h : Heap) (flag : Word) (final : Evm.State)
      (step : $op:ident $xs* h.evm = .next (some flag) final) :
      CallOutcome (applyFunction $p $inst [] [$ws,*]) h (.ok (.word flag)) final := by
    have run : $run [$xs,*] h.evm = .next (some flag) final := step
    solcore_opcode (maxSteps := 240000) $prep:ident fuel 0 [↓run]))
  elabCommand (← `(@[solcore_law] theorem $law:ident $[($xs : Word)]* (h : Heap)
      (valid : ($m).extent ≤ wordModulus) :
      CallOutcome (applyFunction $p $inst [] [$ws,*]) h (.ok (.word (($m).reply h.evm).word)) (($m).after h.evm) :=
    $step:ident $ext $xs* h _ _ (Evm.CallArgs.run_valid _ _ valid)))

open Lean Elab Command in
/-- `solcore_call_invalid k for Prep (xs…) := m`: `k_invalid`, the wrapper's halt when the call's
extent passes addressable memory. -/
local elab "solcore_call_invalid " k:ident " for " prep:ident " (" xs:ident* ")" " := " m:term : command => do
  let ws ← xs.mapM fun x => `(.word $x)
  let inst := mkIdentFrom prep (prep.getId ++ `instantiation)
  let run := mkIdentFrom k (`Evm.Opcode ++ k.getId ++ `run)
  let invalid := suffixed k "_invalid"
  elabCommand (← `(@[solcore_law] theorem $invalid:ident $[($xs : Word)]* (h : Heap)
      (invalid : wordModulus < ($m).extent) :
      CallOutcome (applyFunction $(mkIdent `p) $inst [] [$ws,*]) h (.error (.fault (.halted .invalid))) h.evm := by
    have run : $run [$xs,*] h.evm = .halt .invalid h.evm := Evm.CallArgs.run_invalid _ _ invalid
    solcore_opcode (maxSteps := 240000) $prep:ident fuel 0 [↓run]))

/-- An admitted call's reply is the outside's answer at the cursor: with a `_law` above, the law
at that answer (see the example below). -/
theorem callReply_answer (m : Evm.CallArgs) (s : Evm.State) (answer : Evm.Answer) (asked : m.admitted s = true)
    (response : s.outside.callAt s.outside.cursor (m.question s) = answer) : m.reply s = answer :=
  (m.reply_asked s asked).trans response

/-- The parent after an admitted call is that answer applied. -/
theorem callAfter_answer (m : Evm.CallArgs) (s : Evm.State) (answer : Evm.Answer) (asked : m.admitted s = true)
    (response : s.outside.callAt s.outside.cursor (m.question s) = answer) : m.after s = m.applyReply s answer := by
  rw [Evm.CallArgs.after, callReply_answer m s answer asked response]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem gas_op (h : Heap) :
    CallOutcome (applyFunction p OpGas.instantiation [] []) h
      (.ok (.word (h.evm.outside.gasAt h.evm.outside.cursor))) (advanced h.evm) := by
  solcore_opcode OpGas fuel 0 [advanced]

/-! CALL, STATICCALL, CALLCODE and DELEGATECALL: each one's word is its reply's, and its state
the model's `after`: the reply's bytes copied to the output range, `returndata`, and the cursor
advanced when the call is admitted. CALLCODE and DELEGATECALL also halt past addressable memory. -/

solcore_call_kind call for OpCall (gas target value i n o k) := Evm.CallArgs.mk .call gas target value i n o k
solcore_call_kind staticcall for OpStaticcall (gas target i n o k) :=
  Evm.CallArgs.mk .staticcall gas target Word.zero i n o k
solcore_call_kind callcode for OpCallcode (gas target value i n o k) :=
  Evm.CallArgs.mk .callcode gas target value i n o k
solcore_call_invalid callcode for OpCallcode (gas target value i n o k) :=
  Evm.CallArgs.mk .callcode gas target value i n o k
solcore_call_kind delegatecall for OpDelegatecall (gas target i n o k) :=
  Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k
solcore_call_invalid delegatecall for OpDelegatecall (gas target i n o k) :=
  Evm.CallArgs.mk .delegatecall gas target Word.zero i n o k

/-- A call kind's law at the outside's answer, here STATICCALL's. -/
example (gas target i n o k : Word) (h : Heap) (answer : Evm.Answer)
    (valid : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).extent ≤ wordModulus)
    (asked : (Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).admitted h.evm = true)
    (response : h.evm.outside.callAt h.evm.outside.cursor
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).question h.evm) = answer) :
    CallOutcome (applyFunction p OpStaticcall.instantiation []
      [.word gas, .word target, .word i, .word n, .word o, .word k]) h
      (.ok (.word answer.word))
      ((Evm.CallArgs.mk .staticcall gas target Word.zero i n o k).applyReply h.evm answer) := by
  have law := staticcall_law ext gas target i n o k h valid
  rwa [callAfter_answer _ _ _ asked response, callReply_answer _ _ _ asked response] at law

theorem create_step (v i n : Word) (h : Heap) (w : Word) (final : Evm.State)
    (step : Evm.create v i n h.evm = .next (some w) final) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.ok (.word w)) final := by
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .next (some w) final := step
  solcore_opcode (maxSteps := 240000) OpCreate fuel 0 [↓run]

/-- CREATE with at most `maxInitcodeSize` bytes of init code in addressable memory: the attempt from the
prepared state gives the new address or zero. `CreateArgs.attempt_asked` and `complete_*` give the
outside's answer. -/
@[solcore_law] theorem create_law (v i n : Word) (h : Heap) (small : n.val ≤ maxInitcodeSize)
    (valid : Evm.rangeEnd i.val n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.ok (.word (stepWord ((Evm.CreateArgs.mk v i n none).attempt ((Evm.CreateArgs.mk v i n none).prepared h.evm)))))
      (stepState ((Evm.CreateArgs.mk v i n none).prepared h.evm)
        ((Evm.CreateArgs.mk v i n none).attempt ((Evm.CreateArgs.mk v i n none).prepared h.evm))) := by
  apply create_step ext
  change (Evm.CreateArgs.mk v i n none).run h.evm = _
  rw [Evm.CreateArgs.run_valid _ _ small valid]
  exact create_attempt _ _

/-- More than `maxInitcodeSize` bytes of init code halt. -/
@[solcore_law] theorem create_oversized (v i n : Word) (h : Heap) (large : maxInitcodeSize < n.val) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, large]
  solcore_opcode (maxSteps := 240000) OpCreate fuel 0 [↓run]

/-- Init code past addressable memory halts. -/
@[solcore_law] theorem create_invalid (v i n : Word) (h : Heap) (outside : ¬ i.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate.instantiation [] [.word v, .word i, .word n]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have nz : n.val ≠ 0 := by have := i.isLt; omega
  have run : Evm.Opcode.create.run [v, i, n] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, Evm.withMemory, nz, outside]
  solcore_opcode (maxSteps := 240000) OpCreate fuel 0 [↓run]

theorem create2_step (v i n salt : Word) (h : Heap) (w : Word) (final : Evm.State)
    (step : Evm.create2 v i n salt h.evm = .next (some w) final) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.ok (.word w)) final := by
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .next (some w) final := step
  solcore_opcode (maxSteps := 240000) OpCreate2 fuel 0 [↓run]

/-- CREATE2, as `create_law` with the salt in the address. -/
@[solcore_law] theorem create2_law (v i n salt : Word) (h : Heap) (small : n.val ≤ maxInitcodeSize)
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

@[solcore_law] theorem create2_oversized (v i n salt : Word) (h : Heap) (large : maxInitcodeSize < n.val) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, large]
  solcore_opcode (maxSteps := 240000) OpCreate2 fuel 0 [↓run]

@[solcore_law] theorem create2_invalid (v i n salt : Word) (h : Heap) (outside : ¬ i.val + n.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCreate2.instantiation [] [.word v, .word i, .word n, .word salt]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have nz : n.val ≠ 0 := by have := i.isLt; omega
  have run : Evm.Opcode.create2.run [v, i, n, salt] h.evm = .halt .invalid h.evm := by
    simp [Evm.CreateArgs.run, Evm.withMemory, nz, outside]
  solcore_opcode (maxSteps := 240000) OpCreate2 fuel 0 [↓run]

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
  solcore_opcode OpSelfdestruct fuel 0 [↓run]

/-- A transfer the ledger refuses halts with `invalid`. -/
@[solcore_law] theorem selfdestruct_refused (a : Word) (h : Heap)
    (refused : h.evm.accounts.transfer? h.evm.self (Evm.address160 a) (h.evm.accounts h.evm.self).balance = none) :
    CallOutcome (applyFunction p OpSelfdestruct.instantiation [] [.word a]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have run : Evm.Opcode.selfdestruct.run [a] h.evm = .halt .invalid h.evm := by
    simp [Evm.selfdestruct, Evm.Accounts.destroy?, refused]
  solcore_opcode OpSelfdestruct fuel 0 [↓run]
end

end Solcore.Prove.StdLaws
