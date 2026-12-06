import Solcore.Evm.Yul.Eval

/-! Simplification at the boundary between a block and a symbolic frame. The
expression and statement constructor equations are registered in Eval. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

@[simp] theorem Block.functions_empty (b : Block) (env : Functions) (f : Frame)
    (h : b.definitions (f.names ++ f.hidden) = []) : b.functions env f = .ok env := by
  simp [Block.functions, h]

@[simp] theorem Frame.read_source (f : Frame) (i : Nat) (w : Word)
    (outer : f.inFunction = false) (h : f.source i = some w) :
    f.read (.source i) = .ok w := by simp [Frame.read, outer, h]

@[simp] theorem writeValues_source (env : Functions) (f : Frame) (declare : Bool)
    (i : Nat) (w : Word) (s : State) (outer : f.inFunction = false) :
    writeValues env f declare [.source i] ([w], s) =
      .ok (.regular, { f with state := s, source := update f.source i (some w) }) := by
  simp [writeValues, Frame.writeMany, Frame.writeMany.go, Frame.write, outer, Except.bind]

attribute [simp] Literal.toWord Block.definitions Block.functions Block.run Block.eval withScope
  isObjectName invoke invokeObject


-- Keep the large opcode dispatch match out of symbolic simplification.
@[simp] theorem run_sstore (a b : Word) (s : State) :
    Opcode.sstore.run [a, b] s = .next none (sstore a b s) := rfl

@[simp] theorem run_sload (a : Word) (s : State) :
    Opcode.sload.run [a] s = .next (some (sload a s)) s := rfl

@[simp] theorem run_mstore (a b : Word) (s : State) :
    Opcode.mstore.run [a, b] s = mstore a b s := rfl

@[simp] theorem run_keccak256 (a b : Word) (s : State) :
    Opcode.keccak256.run [a, b] s = keccak256 a b s := rfl

@[simp] theorem run_lt (a b : Word) (s : State) :
    Opcode.lt.run [a, b] s = .next (some (lt a b s)) s := rfl

@[simp] theorem run_revert (a b : Word) (s : State) :
    Opcode.revert.run [a, b] s = revert a b s := rfl

end Solcore.Evm.Yul
