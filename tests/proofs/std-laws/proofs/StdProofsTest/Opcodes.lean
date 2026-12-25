import StdProofs

/-! A law of each group of `std.opcodes`' wrappers, of `std.eip712` and of std's
hashes and of `raw_call`, at arguments a caller writes. -/

namespace Solcore.Prove.StdProofsTest.Opcodes
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Solcore.Prove.Tactic (nominalWord storageRef)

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

/-- `msize()` consumes the answer at the frame's outside cursor. -/
example (h : Heap) :
    CallOutcome (applyFunction p OpMsize.instantiation [] []) h
      (.ok (.word (h.evm.outside.msizeAt h.evm.outside.cursor))) { h.evm with outside := h.evm.outside.advance } :=
  msize_op ext h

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
  OpDelegatecall.law ext _ _ _ _ _ _ h (by simp [Evm.CallArgs.extent, Evm.rangeEnd, show (Word.zero : Word).val = 0 from rfl])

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

/-- `addmod` by a zero modulus reverts with `AddModWithZero()`. -/
example (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p StdAddmod.instantiation [] [uintValue x, uintValue y, uintValue Word.zero]) h
      (.error (.fault (.halted (.revert (errorBytes addModWithZero))))) (errorState addModWithZero h.evm) := by
  simpa [guardedResult, guardedState] using std_addmod_law ext x y Word.zero h

/-- keccak256 of an empty `memory_ref` is the hash of no bytes, wherever it points. -/
example (ptr : Word) (h : Heap) :
    CallOutcome (applyFunction p KeccakRef.instantiation KeccakRef.evidence [memoryRef ptr Word.zero]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (Evm.hashBytes []))) (UnitABI.grow h.evm 0) := by
  have law := keccak_ref_law ext ptr Word.zero h (by have := ptr.isLt; exact Nat.le_of_lt this)
  rw [show (Word.zero : Word).val = 0 from rfl, Evm.readBytes_zero,
    show Evm.rangeEnd ptr.val 0 = 0 from ite_eq_left rfl] at law
  exact law

/-- The EIP-712 domain separator, from a free pointer with 160 bytes above it. -/
example (name version chainId contract : Word) (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p Eip712Domain.instantiation [] [nominalWord Sol.Std.std.bytes32.id name,
      nominalWord Sol.Std.std.bytes32.id version, uintValue chainId, addressValue contract]) h
      (.ok (nominalWord Sol.Std.std.bytes32.id (domainSeparator name version chainId contract)))
      (domainState name version chainId contract h.evm) :=
  eip712DomainSeparator_fits ext name version chainId contract h fits
/-- `raw_call` with a `memory_ref` payload gives whether the outside's reply word is not zero, and
the return data as a `memory<bytes>` at the free pointer the call started from. -/
example (target value ptr len : Word) (h : Heap) (fits : ptr.val + len.val ≤ wordModulus)
    (room : (freePtr h.evm).val + 32 + (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len
      (advanced h.evm)).bytes.length < wordModulus) :
    CallOutcome (applyFunction p RawCallRef.instantiation RawCallRef.evidence
      [addressValue target, uintValue value, memoryRef ptr len]) h
      (.ok (.product (.bool (decide ((rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len
          (advanced h.evm)).word ≠ Word.zero)))
        (storageRef Sol.Std.std.memory.id
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) (freePtr h.evm))))
      (rawCallState (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)) :=
  rawCall_ref_law ext target value ptr len h fits room
end

end Solcore.Prove.StdProofsTest.Opcodes
