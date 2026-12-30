import StdProofs.Dispatch
import StdProofs.MemoryWords
import StdProofs.Base.Grow

/-! The unit ABI encoder and the RETURN at the end of a successful callback: `abi_encode` at `()`
writes a zero length at the free pointer (`unitEncoded`), and `dispatch_return` is `do_exec` at
`() → ()` from the callback's return to RETURN's frame output (`unitDispatchEnd`). The memory words
it builds on are `MemoryWords`'. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary storageRef)

local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy
local notation "w32" => Word.ofNatModulo 32

solcore_prepare Sol.Std.std.subWord.definition as SubWord
solcore_prepare Sol.Std.std.«impl#Sub<word>».sub.definition as MinusWord
solcore_prepare Sol.Std.std.«impl#ABIEncode<()>».encodeInto.definition as UnitEncodeInto
solcore_prepare Sol.Std.std.abi_encode.definition as EncodeUnit at [.unit] with evidenceDictionary
  [implEvidence Sol.Std.std.«impl#ABIAttribs<()>».signature [] [], implEvidence Sol.Std.std.«impl#ABIEncode<()>».signature [] []]
solcore_word_rep Sol.Std.std.«impl#Typedef<memory($0),word>» as RepMemoryBytes at [bytesTy] using memBytes
solcore_prepare Sol.Std.std.«impl#MemoryPointer<memory(bytes)>».ptr.definition as MemBytesPtr
solcore_prepare Sol.Std.std.«impl#MemorySize<memory(bytes)>».len.definition as MemBytesLen

open UnitABI

/-- `abi_encode(())` writes length 0 at `ptr`, the old free pointer, then `ptr.add w32` at 64. -/
def unitEncoded (s : Evm.State) : Evm.State :=
  let ptr := freePtr s
  storeAt (storeAt (grow s 96) ptr.val Word.zero) 64 (ptr.add w32)

/-- Encoding a unit result leaves storage unchanged. The proof goes write by write: by `rfl` the
kernel runs out of memory. -/
theorem storage_unitEncoded (s : Evm.State) : (unitEncoded s).storage = s.storage :=
  (storage_storeAt _ _ _).trans ((storage_storeAt _ _ _).trans (storage_after_grow s 96))

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem subWord_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p SubWord.instantiation [] [.word x, .word y]) h (.ok (.word (x.sub y))) h.evm := by
  have sub := OpcodeLaw.sub ext
  solcore_run SubWord [Evm.sub]

@[solcore_law] theorem minusWord_law (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (MinusWord.body p) [] [.word x, .word y]) h (.ok (.word (x.sub y))) h.evm := by
  solcore_run MinusWord

@[solcore_law] theorem unitEncodeInto_law (x base off tail : Value) (h : Heap) :
    CallOutcome (invokeBody p (UnitEncodeInto.body p) [] [x, base, off, tail]) h (.ok tail) h.evm := by
  solcore_run UnitEncodeInto

@[solcore_law] theorem abiEncodeUnit_law (h : Heap) (fits : (freePtr h.evm).val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit]) h
      (.ok (memBytes (freePtr h.evm))) (unitEncoded h.evm) := by
  have store (cells : List Cell) := mstore_law ext (freePtr h.evm) Word.zero ⟨cells, grow h.evm 96⟩ fits
  solcore_run EncodeUnit [unitEncoded, storageRef]

@[solcore_law] theorem abiEncodeUnit_invalid (h : Heap) (outside : ¬ (freePtr h.evm).val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [.unit]) h
      (.error (.fault (.halted .invalid))) (grow h.evm 96) := by
  have bad (cells : List Cell) := mstore_invalid ext (freePtr h.evm) Word.zero ⟨cells, grow h.evm 96⟩ outside
  solcore_run EncodeUnit

@[solcore_law] theorem memoryBytes_ptr (o : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemBytesPtr.body p) [] [memBytes o]) h (.ok (.word (o.add w32))) h.evm := by
  solcore_run MemBytesPtr

@[solcore_law] theorem memoryBytes_len (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemBytesLen.body p) [] [memBytes o]) h
      (.ok (.word (Evm.readWord h.evm.memory o.val))) (grow h.evm (o.val + 32)) := by
  have load (h : Heap) := mload_law ext o h fits
  solcore_run MemBytesLen

/-- Encode the unit result and end the frame. A callback may have overwritten the free
pointer, so the final length is read from the encoded memory exactly as in std. -/
def unitDispatchEnd (s : Evm.State) : Evm.Halt × Evm.State :=
  let ptr := freePtr s
  if ptr.val + 32 ≤ wordModulus then
    let encoded := unitEncoded s
    frameOutput (ptr.add w32) (Evm.readWord encoded.memory ptr.val) (grow encoded (ptr.val + 32))
  else (.invalid, grow s 96)

omit ext in
theorem unitEncoded_length (s : Evm.State) (above : 96 ≤ (freePtr s).val) :
    Evm.readWord (unitEncoded s).memory (freePtr s).val = Word.zero := by
  change Evm.readWord (Evm.writeWord (Evm.writeWord _ _ _) 64 _) _ = _
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr above), Evm.readWord_writeWord]

omit ext in
theorem unitDispatchEnd_output (s : Evm.State) (above : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 32 ≤ wordModulus) : unitDispatchEnd s = (.output [], unitEncoded s) := by
  simp only [unitDispatchEnd, ite_eq_left fits, unitEncoded_length s above, frameOutput, show Word.zero.val = 0 by rfl]
  simp [grow, unitEncoded, storeAt, Nat.max_assoc, Nat.max_left_comm, Nat.max_comm]

/-- The only calldata premise is the four-byte head. The callback may return unit in any EVM state. -/
@[solcore_law] theorem dispatch_return (fn : GlobalFunction) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.unit]) h
      (.ok .unit) (effect h.evm)) (args rets : Value) (h : Heap)
    (header : Word.ofNatModulo 4 ≤ Evm.calldatasize h.evm) :
    let endFrame := unitDispatchEnd (effect h.evm)
    CallOutcome (applyFunction p Dispatch.instantiation Dispatch.evidence [args, rets, .global fn]) h
      (.error (.fault (.halted endFrame.1))) endFrame.2 := by
  have invoked (h : Heap) : CallOutcome (invokeBody p (InvokeUnit.body p) [] [.global fn, .unit]) h
      (.ok .unit) (effect h.evm) := by solcore_run InvokeUnit
  have four : Word.zero.add (Word.ofNatModulo 4) = Word.ofNatModulo 4 := rfl
  have decoded := abiDecodeUnit_law ext
  simp only [storageRef, TypeSystem.Ty.word, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany,
    List.foldl_cons, List.foldl_nil] at decoded
  have finish := return_law ext
  dsimp only
  by_cases fits : (freePtr (effect h.evm)).val + 32 ≤ wordModulus <;>
    solcore_run Dispatch [header, four, fits, unitDispatchEnd, guardedResult, guardedState]

end Solcore.Prove.StdLaws
