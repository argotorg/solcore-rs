import StdProofs.Dispatch
import Solcore.Core.Internal.PrimitiveLaws

/-! The unit ABI encoder and the RETURN at the end of a successful callback (ported from
solcore-lean's `Std/Laws/UnitDispatch.lean`; unchanged against the head std). -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary storageRef)

local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy
local notation "w32" => Word.ofNatModulo 32
local notation "w64" => Word.ofNatModulo 64

solcore_prepare Sol.Std.opcodes.mload.definition as Mload
solcore_prepare Sol.Std.opcodes.return_.definition as ReturnOp
solcore_prepare Sol.Std.std.get_free_memory.definition as GetFree
solcore_prepare Sol.Std.std.set_free_memory.definition as SetFree
solcore_prepare Sol.Std.std.subWord.definition as SubWord
solcore_prepare Sol.Std.std.«impl#Sub<word>».sub.definition as MinusWord
solcore_prepare Sol.Std.std.«impl#ABIEncode<()>».encodeInto.definition as UnitEncodeInto
solcore_prepare Sol.Std.std.abi_encode.definition as EncodeUnit at [.unit] with evidenceDictionary
  [discharge Sol.Std.std.«impl#ABIAttribs<()>».signature [] [], discharge Sol.Std.std.«impl#ABIEncode<()>».signature [] []]
solcore_word_rep Sol.Std.std.«impl#Typedef<memory($0),word>» as RepMemoryBytes at [bytesTy] using memBytes
solcore_prepare Sol.Std.std.«impl#MemoryPointer<memory(bytes)>».ptr.definition as MemBytesPtr
solcore_prepare Sol.Std.std.«impl#MemorySize<memory(bytes)>».len.definition as MemBytesLen

def freePtr (s : Evm.State) := Evm.readWord s.memory 64

namespace UnitABI
/-- Reading memory expands its active extent and preserves all bytes. -/
def grow (s : Evm.State) (extent : Nat) : Evm.State :=
  {s with memorySize := Evm.expandedSize s.memorySize extent}

def storeAt (s : Evm.State) (o : Nat) (v : Word) : Evm.State :=
  {s with memory := Evm.writeWord s.memory o v, memorySize := Evm.expandedSize s.memorySize (o + 32)}

end UnitABI
open UnitABI

/-- Write a zero length header at the old free pointer, then advance the pointer by one word. -/
def unitEncoded (s : Evm.State) : Evm.State :=
  let ptr := freePtr s
  storeAt (storeAt (grow s 96) ptr.val Word.zero) 64 (ptr.add w32)

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem mload_law (o : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p Mload.instantiation [] [.word o]) h
      (.ok (.word (Evm.readWord h.evm.memory o.val))) (grow h.evm (o.val + 32)) := by
  have step : Evm.mload o h.evm = .next (some (Evm.readWord h.evm.memory o.val)) (grow h.evm (o.val + 32)) := by
    simp [Evm.mload, Evm.withMemory, fits, grow]
  solcore_opcode Mload at 0 [step]

theorem mstore_law (o v : Word) (h : Heap) (fits : o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word o, .word v]) h (.ok .unit) (storeAt h.evm o.val v) := by
  apply OpcodeLaw.mstore ext
  simp [Evm.mstore, Evm.withMemory, fits, storeAt]

theorem mstore_invalid (o v : Word) (h : Heap) (outside : ¬ o.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word o, .word v]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mstore o v h.evm = .halt .invalid h.evm := by simp [Evm.mstore, Evm.withMemory, outside]
  solcore_opcode Mstore at 0 [step]

@[solcore_law] theorem getFree_law (h : Heap) :
    CallOutcome (applyFunction p GetFree.instantiation [] []) h (.ok (.word (freePtr h.evm))) (grow h.evm 96) := by
  have load (h : Heap) := mload_law ext w64 h (by decide)
  solcore_run GetFree [freePtr, show (w64).val = 64 by decide]

@[solcore_law] theorem setFree_law (v : Word) (h : Heap) :
    CallOutcome (applyFunction p SetFree.instantiation [] [.word v]) h (.ok .unit) (storeAt h.evm 64 v) := by
  have store (v : Word) (h : Heap) := mstore_law ext w64 v h (by decide)
  solcore_run SetFree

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

/-- The frame output, including the zero-length and out-of-range cases of EVM RETURN. -/
def frameOutput (o n : Word) (s : Evm.State) : Evm.Halt × Evm.State :=
  if n.val = 0 then (.output [], s)
  else if o.val + n.val ≤ wordModulus then
    (.output (Evm.readBytes s.memory o.val n.val), grow s (o.val + n.val))
  else (.invalid, s)

theorem return_law (o n : Word) (h : Heap) :
    CallOutcome (applyFunction p ReturnOp.instantiation [] [.word o, .word n]) h
      (.error (.fault (.halted (frameOutput o n h.evm).1))) (frameOutput o n h.evm).2 := by
  have step : Evm.«return» o n h.evm = .halt (frameOutput o n h.evm).1 (frameOutput o n h.evm).2 := by
    by_cases empty : n.val = 0
    · simp [Evm.«return», Evm.withMemory, frameOutput, empty]
    · by_cases fits : o.val + n.val ≤ wordModulus <;> simp [Evm.«return», Evm.withMemory, frameOutput, empty, fits, grow]
  solcore_opcode ReturnOp at 0 [step]

/-- Encode the unit result and end the frame. A callback may have overwritten the free
pointer, so the final length is read from the encoded memory exactly as in std. -/
def unitDispatchEnd (s : Evm.State) : Evm.Halt × Evm.State :=
  let ptr := freePtr s
  if ptr.val + 32 ≤ wordModulus then
    let encoded := unitEncoded s
    frameOutput (ptr.add w32) (Evm.readWord encoded.memory ptr.val) (grow encoded (ptr.val + 32))
  else (.invalid, grow s 96)

omit ext in
theorem unitEncoded_free (s : Evm.State) :
    Evm.readWord (unitEncoded s).memory 64 = (freePtr s).add w32 := Evm.readWord_writeWord ..

omit ext in
theorem unitEncoded_length (s : Evm.State) (above : 96 ≤ (freePtr s).val) :
    Evm.readWord (unitEncoded s).memory (freePtr s).val = Word.zero := by
  change Evm.readWord (Evm.writeWord (Evm.writeWord _ _ _) 64 _) _ = _
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr above), Evm.readWord_writeWord]

omit ext in
theorem unitDispatchEnd_output (s : Evm.State) (above : 96 ≤ (freePtr s).val)
    (fits : (freePtr s).val + 32 ≤ wordModulus) : unitDispatchEnd s = (.output [], unitEncoded s) := by
  simp only [unitDispatchEnd, if_pos fits, unitEncoded_length s above, frameOutput, show Word.zero.val = 0 by rfl]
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

theorem dispatch_unit_output (fn : GlobalFunction) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.unit]) h
      (.ok .unit) (effect h.evm)) (args rets : Value) (h : Heap)
    (header : Word.ofNatModulo 4 ≤ Evm.calldatasize h.evm)
    (above : 96 ≤ (freePtr (effect h.evm)).val) (fits : (freePtr (effect h.evm)).val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p Dispatch.instantiation Dispatch.evidence [args, rets, .global fn]) h
      (.error (.fault (.halted (.output [])))) (unitEncoded (effect h.evm)) := by
  have run := dispatch_return ext fn effect callback args rets h header
  simpa only [unitDispatchEnd_output _ above fits] using run

attribute [solcore_law] mload_law return_law

end Solcore.Prove.StdLaws
