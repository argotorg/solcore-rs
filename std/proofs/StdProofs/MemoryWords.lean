import StdProofs.Opcodes
import Solcore.Core.Internal.PrimitiveLaws

/-! Memory by the word: the free pointer at 64, MLOAD and MSTORE of one word, std's
`get_free_memory` and `set_free_memory`, and RETURN's frame output. Every ABI encoder and the entry
use these. A read only grows memory's active extent (`UnitABI.grow`); a write stores one word and
grows it (`UnitABI.storeAt`). -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.std.get_free_memory.definition as GetFree
solcore_prepare Sol.Std.std.set_free_memory.definition as SetFree

/-- std's free-memory pointer, the word at memory 64. -/
def freePtr (s : Evm.State) := Evm.readWord s.memory 64

namespace UnitABI
/-- Reading memory expands its active extent and preserves all bytes. -/
def grow (s : Evm.State) (extent : Nat) : Evm.State :=
  {s with memorySize := Evm.expandedSize s.memorySize extent}

/-- Write one word at `o` and expand the active extent over it. -/
def storeAt (s : Evm.State) (o : Nat) (v : Word) : Evm.State :=
  {s with memory := Evm.writeWord s.memory o v, memorySize := Evm.expandedSize s.memorySize (o + 32)}

end UnitABI
open UnitABI

/-- Writing a word to memory leaves storage unchanged. -/
theorem storage_storeAt (s : Evm.State) (o : Nat) (v : Word) :
    (storeAt s o v).storage = s.storage := rfl

/-- The frame output, including the zero-length and out-of-range cases of EVM RETURN. -/
def frameOutput (o n : Word) (s : Evm.State) : Evm.Halt × Evm.State :=
  if n.val = 0 then (.output [], s)
  else if o.val + n.val ≤ wordModulus then
    (.output (Evm.readBytes s.memory o.val n.val), grow s (o.val + n.val))
  else (.invalid, s)

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem mload_law (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMload.instantiation [] [.word o]) h
      (.ok (.word (Evm.readWord h.evm.memory o.val))) (grow h.evm (o.val + 32)) := by
  have step : Evm.mload o h.evm = .next (some (Evm.readWord h.evm.memory o.val)) (grow h.evm (o.val + 32)) := by
    simp [Evm.mload, Evm.withMemory, fits, grow]
  solcore_opcode OpMload fuel 0 [step]

theorem mstore_law (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word o, .word v]) h (.ok .unit) (storeAt h.evm o.val v) := by
  apply OpcodeLaw.mstore ext
  simp [Evm.mstore, Evm.withMemory, fits, storeAt]

theorem mstore_invalid (o v : Word) (h : Heap) (outside : ¬ o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word o, .word v]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mstore o v h.evm = .halt .invalid h.evm := by simp [Evm.mstore, Evm.withMemory, outside]
  solcore_opcode OpMstore fuel 0 [step]

@[solcore_law] theorem getFree_law (h : Heap) :
    CallOutcome (applyFunction p GetFree.instantiation [] []) h (.ok (.word (freePtr h.evm))) (grow h.evm 96) := by
  have load (h : Heap) := mload_law ext (Word.ofNatModulo 64) h (by decide)
  solcore_run GetFree [freePtr, show (Word.ofNatModulo 64).val = 64 by decide]

@[solcore_law] theorem setFree_law (v : Word) (h : Heap) :
    CallOutcome (applyFunction p SetFree.instantiation [] [.word v]) h (.ok .unit) (storeAt h.evm 64 v) := by
  have store (v : Word) (h : Heap) := mstore_law ext (Word.ofNatModulo 64) v h (by decide)
  solcore_run SetFree

@[solcore_law] theorem return_law (o n : Word) (h : Heap) :
    CallOutcome (applyFunction p OpReturn.instantiation [] [.word o, .word n]) h
      (.error (.fault (.halted (frameOutput o n h.evm).1))) (frameOutput o n h.evm).2 := by
  have step : Evm.«return» o n h.evm = .halt (frameOutput o n h.evm).1 (frameOutput o n h.evm).2 := by
    by_cases empty : n.val = 0
    · simp [Evm.«return», Evm.withMemory, frameOutput, empty]
    · by_cases fits : o.val + n.val ≤ wordModulus <;> simp [Evm.«return», Evm.withMemory, frameOutput, empty, fits, grow]
  solcore_opcode OpReturn fuel 0 [step]

end Solcore.Prove.StdLaws
