import Solcore.Evm.Yul

/-! Yul blocks that read the frame's outside answers. -/

set_option autoImplicit false

namespace Tests.EvmOutside

open Solcore.Core (Word wordModulus)
open Solcore.Evm hiding Block
open Solcore.Evm.Yul

private abbrev lit (w : Word) : Expr := .lit (.word w)
private abbrev z := Word.zero
private abbrev w32 := Word.ofNatModulo 32
private abbrev op (o : Opcode) (args : List Expr) := Expr.call (.opcode o) (.ofList args)

theorem memory_answers (src : Source) (s : State) (size : Word) :
    Block.run 0 (.ofList [.assign [.source 0] (op .memoryguard [lit size]),
      .assign [.source 1] (op .msize [])]) src s =
    .done (update (update src 0 (some (memoryguard size s))) 1 (some (s.outside.msizeAt s.outside.cursor)))
      { s with outside := s.outside.advance } := rfl

def copyArgs (g dst : Word) : CallArgs := ⟨.staticcall, g, dst, z, z, z, z, w32⟩

private abbrev staticExpr (g dst : Word) :=
  op .staticcall [lit g, lit dst, lit z, lit z, lit z, lit w32]

private theorem copy_valid (g dst : Word) : (copyArgs g dst).extent ≤ wordModulus := by change 32 ≤ wordModulus; decide

private theorem copy_admitted (g dst : Word) (s : State) (depth : s.call.depth < 1024) :
    (copyArgs g dst).admitted s = true := by simp [copyArgs, CallArgs.admitted, CallArgs.entryAccounts, depth]

private theorem mload_copy (g dst : Word) (s : State) (bytes : Bytes) (effects : Effects)
    (answer : (copyArgs g dst).reply s = .success bytes effects) (length : 32 ≤ bytes.length) :
    mload z ((copyArgs g dst).after s) =
    .next (some (wordOfBytes (bytes.take 32))) ((copyArgs g dst).after s) := by
  have read := (copyArgs g dst).after_output s
  change readBytes _ 0 (min 32 _) = List.take 32 _ at read
  rw [answer] at read
  simp only [Answer.bytes, Nat.min_eq_left length] at read
  have size : 32 ≤ ((copyArgs g dst).after s).memorySize := by
    rw [CallArgs.after_size, show (copyArgs g dst).extent = 32 by rfl]
    exact Nat.le_max_right ..
  simp only [mload, withMemory, show z.val = 0 by rfl, show ¬ (32 = 0) by decide, ite_false, show 0 + 32 ≤ wordModulus by decide,
    ite_true, expandedSize, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul, Nat.max_eq_left size]
  change Result.next (some (wordOfBytes (readBytes _ 0 32))) _ = _
  rw [read]

/-- The two source outputs are the CALL status and the first big-endian output word. -/
theorem staticcall_first_word (fuel : Nat) (src : Source) (s : State) (g dst : Word)
    (bytes : Bytes) (effects : Effects) (depth : s.call.depth < 1024) (length : 32 ≤ bytes.length)
    (answer : s.outside.callAt s.outside.cursor ((copyArgs g dst).question s) = .success bytes effects) :
    Block.run fuel (.ofList [.assign [.source 0] (staticExpr g dst),
      .assign [.source 1] (op .mload [lit z])]) src s =
    .done (update (update src 0 (some (Word.ofNatModulo 1))) 1 (some (wordOfBytes (bytes.take 32))))
      ((copyArgs g dst).after s) := by
  have r := (copyArgs g dst).reply_asked s (copy_admitted g dst s depth)
  rw [answer] at r
  have step : Opcode.staticcall.run [g,dst,z,z,z,w32] s =
      .next (some (Word.ofNatModulo 1)) ((copyArgs g dst).after s) := by
    rw [show Opcode.staticcall.run [g,dst,z,z,z,w32] s = (copyArgs g dst).run s by rfl,
      CallArgs.run_valid _ _ (copy_valid g dst), r, Answer.word]
  have load := mload_copy g dst s bytes effects r length
  simp [Block.ofList, Args.ofList, step, show Opcode.mload.run [z] ((copyArgs g dst).after s) =
    mload z ((copyArgs g dst).after s) by rfl, load]

/-- EVM RETURN of the first output word, including the old suffix for a short reply. -/
theorem staticcall_return_bytes (fuel : Nat) (src : Source) (s : State) (g dst : Word)
    (bytes : Bytes) (effects : Effects) (depth : s.call.depth < 1024)
    (answer : s.outside.callAt s.outside.cursor ((copyArgs g dst).question s) = .success bytes effects) :
    Block.run fuel (.ofList [.expr (op .pop [staticExpr g dst]),
      .expr (op .«return» [lit z, lit w32])]) src s =
    .halt (.output (bytes.take 32 ++ readBytes s.memory (min 32 bytes.length) (32 - min 32 bytes.length)))
      ((copyArgs g dst).after s) := by
  let m := copyArgs g dst
  have ask := copy_admitted g dst s depth
  have r := (m.reply_asked s ask).trans answer
  have step := m.run_answer s _ (copy_valid g dst) ask answer
  change Opcode.staticcall.run [g,dst,z,z,z,w32] s = _ at step
  have window := m.after_window s
  simp only [r, Answer.bytes, show m.outSize.val = 32 by rfl,
    show m.outOffset.val = 0 by rfl, Nat.zero_add] at window
  have size : 32 ≤ (m.after s).memorySize := by
    rw [CallArgs.after_size, show m.extent = 32 by rfl]
    exact Nat.le_max_right ..
  have ret : Opcode.«return».run [z,w32] (m.after s) =
      .halt (.output (bytes.take 32 ++ readBytes s.memory (min 32 bytes.length) (32 - min 32 bytes.length)))
        (m.after s) := by
    change Solcore.Evm.«return» z w32 _ = _
    simp only [Solcore.Evm.«return», withMemory, show w32.val = 32 by decide, show z.val = 0 by rfl,
      show ¬ (32 = 0) by decide, ite_false, show 0 + 32 ≤ wordModulus by decide, ite_true,
      expandedSize, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul, Nat.max_eq_left size, window]
  have popStep (w : Word) (u : State) : Opcode.pop.run [w] u = .next none u := rfl
  simp [Block.ofList, Args.ofList, -Opcode.run_staticcall, step, popStep, ret]
  rfl

/-- No assumptions on the outside, returned status, returned effects, or depth. -/
theorem staticcall_preserves_store (fuel : Nat) (src : Source) (s : State) (slot value g dst : Word) :
    Block.run fuel (.ofList [.expr (op .sstore [lit slot, lit value]),
      .expr (op .pop [staticExpr g dst]), .assign [.source 0] (op .sload [lit slot])]) src s =
    .done (update src 0 (some value)) ((copyArgs g dst).after (sstore slot value s)) := by
  let t := sstore slot value s
  have step := (copyArgs g dst).run_valid t (copy_valid g dst)
  change Opcode.staticcall.run [g,dst,z,z,z,w32] t = _ at step
  have load : sload slot ((copyArgs g dst).after t) = value := by
    change ((copyArgs g dst).after t).storage slot = value
    rw [CallArgs.static_storage _ _ rfl]
    exact sload_sstore_same ..
  have popStep (w : Word) (u : State) : Opcode.pop.run [w] u = .next none u := rfl
  dsimp only [t] at step load
  simp [Block.ofList, Args.ofList, -Opcode.run_staticcall, step, popStep, load]

def probeArgs (g dst : Word) : CallArgs := ⟨.call, g, dst, z, z, z, z, z⟩

theorem call_failure_reverts (fuel : Nat) (src : Source) (s : State) (g dst : Word) (data : Bytes)
    (depth : s.call.depth < 1024)
    (answer : s.outside.callAt s.outside.cursor ((probeArgs g dst).question s) = .failure data) :
    Block.run fuel (.ofList [.if_ (op .iszero [op .call [lit g, lit dst, lit z, lit z, lit z, lit z, lit z]])
      (.ofList [.expr (op .revert [lit z, lit z])])]) src s =
    .halt (.revert []) { s with returndata := data, outside := s.outside.advance } := by
  let m := probeArgs g dst
  have admitted : m.admitted s = true := by
    simp [m, probeArgs, CallArgs.admitted, CallArgs.entryAccounts, Accounts.transfer?, depth]
  have r := (m.reply_asked s admitted).trans answer
  have step := m.run_valid s (show m.extent ≤ wordModulus by change 0 ≤ wordModulus; exact Nat.zero_le _)
  rw [r, m.after_failure s r] at step
  change Opcode.call.run [g,dst,z,z,z,z,z] s = _ at step
  simp only [Answer.word, show m.outSize.val = 0 by rfl, List.take_zero, writeBytes_nil,
    show m.extent = 0 by rfl, expandedSize, Nat.reduceAdd, Nat.reduceDiv,
    Nat.zero_mul, Nat.max_zero, admitted, ite_true] at step
  have iz (u : State) : Opcode.iszero.run [z] u = .next (some (Word.ofNatModulo 1)) u := rfl
  simp [Block.ofList, Args.ofList, -Opcode.run_call, step, iz, show Word.ofNatModulo 1 ≠ z by decide, revert, withMemory,
    show z.val = 0 by rfl]

end Tests.EvmOutside
