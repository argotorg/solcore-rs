import Solcore.Prove.Std.Laws.ABI.Heads
import Solcore.Prove.Std.Laws.UnitDispatch

/-! One-word ABI results, the free-memory header, and the final read and RETURN. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
local notation "w32" => Word.ofNatModulo 32
local notation "memBytes" => storageRef Sol.Std.std.memory.id (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

solcore_prepare Sol.Std.std.frombool.definition as FromBool
solcore_prepare Sol.Std.std.«impl#ABIEncode<bool>».encodeInto.definition as BoolInto
solcore_prepare Sol.Std.std.«impl#ABIEncode<uint256>».encodeInto.definition as UintInto
solcore_prepare Sol.Std.std.«impl#ABIEncode<address>».encodeInto.definition as AddressInto
solcore_data BoolInto.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<bool>».signature [] []
solcore_data UintInto.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<uint256>».signature [] []
solcore_data AddressInto.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<address>».signature [] []
solcore_data UnitEncodeInto.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<()>».signature [] []
solcore_prepare Sol.Std.std.abi_encode.definition as EncodeBool at [.bool]
  with evidenceDictionary [BoolHead.member, BoolInto.member]
solcore_prepare Sol.Std.std.abi_encode.definition as EncodeUint at [uintTy]
  with evidenceDictionary [UintHead.member, UintInto.member]

solcore_prepare Sol.Std.std.abi_encode.definition as EncodeAddress at [addressTy]
  with evidenceDictionary [AddressHead.member, AddressInto.member]

/-- The byte contents are three ordered writes. The payload precedes the length and the new free pointer. -/
def wordBufferAt (ptr : Word) (s : Evm.State) (v : Word) : Evm.State :=
  let payload := ptr.add w32
  storeAt (storeAt (storeAt (grow s 96) (ptr.val + 32) v) ptr.val w32) 64 (payload.add w32)

def wordEncoded (s : Evm.State) (v : Word) := wordBufferAt (freePtr s) s v

private theorem payload_val {ptr : Word} (fits : ptr.val + 64 ≤ wordModulus) :
    (ptr.add w32).val = ptr.val + 32 := by
  change (ptr.val + 32) % wordModulus = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem payload_length (a : Word) : (a.add w32).sub a = w32 := by
  apply Fin.ext
  change ((wordModulus - a.val) + ((a.val + 32) % wordModulus)) % wordModulus = 32
  rw [Nat.add_mod_mod, show wordModulus - a.val + (a.val + 32) = wordModulus + 32 by have := a.isLt; omega]
  rfl

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem frombool_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p FromBool.instantiation [] [.bool b]) h (.ok (.word (flagWord b))) h.evm := by
  cases b <;> solcore_run FromBool [flagWord]

@[solcore_law] theorem boolEncodeInto_law (b : Bool) (base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (BoolInto.body p) [] [.bool b, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val (flagWord b)) := by
  have store (h : Heap) := mstore_law ext (base.add off) (flagWord b) h fits
  solcore_run BoolInto

@[solcore_law] theorem uintEncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (UintInto.body p) [] [uintValue w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  solcore_run UintInto

@[solcore_law] theorem addressEncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (AddressInto.body p) [] [addressValue w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  solcore_run AddressInto

/-- The allocation can fail at either MSTORE. The second failure keeps the payload write. -/
def wordAllocationAt (ptr : Word) (s : Evm.State) (v : Word) : Option Word × Evm.State :=
  let dataPtr := ptr.add w32
  let initial := grow s 96
  if dataPtr.val + 32 ≤ wordModulus then
    let payload := storeAt initial dataPtr.val v
    if ptr.val + 32 ≤ wordModulus then
      (some ptr, storeAt (storeAt payload ptr.val w32) 64 (dataPtr.add w32))
    else (none, payload)
  else (none, initial)

def wordAllocation (s : Evm.State) (v : Word) := wordAllocationAt (freePtr s) s v

solcore_data bufferResult : Option Word → Except Stop Value := fun
  | none => .error (.fault (.halted .invalid))
  | some ptr => .ok (memBytes ptr)

omit ext in
theorem wordAllocation_fits (s : Evm.State) (v : Word) (fits : (freePtr s).val + 64 ≤ wordModulus) :
    wordAllocation s v = (some (freePtr s), wordEncoded s v) := by
  simp [wordAllocation, wordAllocationAt, wordEncoded, wordBufferAt, payload_val fits, show (freePtr s).val + 32 ≤ wordModulus by omega,
    show (freePtr s).val + 32 + 32 ≤ wordModulus by omega]

@[solcore_law] theorem boolEncodeInto_invalid (b : Bool) (base off : Word) (tail : Value) (h : Heap)
    (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (BoolInto.body p) [] [.bool b, .word base, .word off, tail]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have store (h : Heap) := mstore_invalid ext (base.add off) (flagWord b) h bad
  solcore_run BoolInto

@[solcore_law] theorem uintEncodeInto_invalid (w base off : Word) (tail : Value) (h : Heap)
    (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (UintInto.body p) [] [uintValue w, .word base, .word off, tail]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have store (h : Heap) := mstore_invalid ext (base.add off) w h bad
  solcore_run UintInto

@[solcore_law] theorem addressEncodeInto_invalid (w base off : Word) (tail : Value) (h : Heap)
    (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (AddressInto.body p) [] [addressValue w, .word base, .word off, tail]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have store (h : Heap) := mstore_invalid ext (base.add off) w h bad
  solcore_run AddressInto

private structure AllocationCases (call : EvalM Value) (h : Heap) (ptr v : Word) : Prop where
  success : ∀ (_ : (ptr.add w32).val + 32 ≤ wordModulus) (_ : ptr.val + 32 ≤ wordModulus),
    CallOutcome call h (.ok (memBytes ptr))
      (storeAt (storeAt (storeAt (grow h.evm 96) (ptr.add w32).val v) ptr.val w32)
        64 ((ptr.add w32).add w32))
  badHeader : ∀ (_ : (ptr.add w32).val + 32 ≤ wordModulus) (_ : ¬ ptr.val + 32 ≤ wordModulus),
    CallOutcome call h (.error (.fault (.halted .invalid))) (storeAt (grow h.evm 96) (ptr.add w32).val v)
  badPayload : ∀ (_ : ¬ (ptr.add w32).val + 32 ≤ wordModulus),
    CallOutcome call h (.error (.fault (.halted .invalid))) (grow h.evm 96)

omit ext in
private theorem AllocationCases.outcome {call h ptr v} (cases : AllocationCases call h ptr v) :
    let a := wordAllocationAt ptr h.evm v
    CallOutcome call h (bufferResult a.1) a.2 := by
  by_cases dataFits : (ptr.add w32).val + 32 ≤ wordModulus
  · by_cases headerFits : ptr.val + 32 ≤ wordModulus
    · simpa only [wordAllocationAt, if_pos dataFits, if_pos headerFits, bufferResult] using cases.success dataFits headerFits
    · simpa only [wordAllocationAt, if_pos dataFits, if_neg headerFits, bufferResult] using cases.badHeader dataFits headerFits
  · simpa only [wordAllocationAt, if_neg dataFits, bufferResult] using cases.badPayload dataFits

local macro "encode_word " body:ident into:ident invalid:ident value:ident heap:ident ext:ident : tactic =>
  `(tactic|
    (constructor
     · intro df hf
       have payload (h' : Heap) := $into $ext $value ((freePtr ($heap).evm).add w32) Word.zero
         (.word (((freePtr ($heap).evm).add w32).add w32)) h' (by simpa only [Word.add_zero] using df)
       have store (h' : Heap) (v : Word) := mstore_law $ext (freePtr ($heap).evm) v h' hf
       solcore_run $body:ident [storageRef, Word.add_zero, payload_length]
     · intro df hf
       have payload (h' : Heap) := $into $ext $value ((freePtr ($heap).evm).add w32) Word.zero
         (.word (((freePtr ($heap).evm).add w32).add w32)) h' (by simpa only [Word.add_zero] using df)
       have store (h' : Heap) := mstore_invalid $ext (freePtr ($heap).evm) w32 h' hf
       solcore_run $body:ident [Word.add_zero, payload_length]
     · intro df
       have payload (h' : Heap) := $invalid $ext $value ((freePtr ($heap).evm).add w32) Word.zero
         (.word (((freePtr ($heap).evm).add w32).add w32)) h' (by simpa only [Word.add_zero] using df)
       solcore_run $body:ident [Word.add_zero]))

private theorem boolAllocationCases (b : Bool) (h : Heap) :
    AllocationCases (applyFunction p EncodeBool.instantiation EncodeBool.evidence [.bool b]) h (freePtr h.evm) (flagWord b) := by
  encode_word EncodeBool boolEncodeInto_law boolEncodeInto_invalid b h ext

private theorem uintAllocationCases (v : Word) (h : Heap) :
    AllocationCases (applyFunction p EncodeUint.instantiation EncodeUint.evidence [uintValue v]) h (freePtr h.evm) v := by
  encode_word EncodeUint uintEncodeInto_law uintEncodeInto_invalid v h ext

private theorem addressAllocationCases (v : Word) (h : Heap) :
    AllocationCases (applyFunction p EncodeAddress.instantiation EncodeAddress.evidence [addressValue v]) h (freePtr h.evm) v := by
  encode_word EncodeAddress addressEncodeInto_law addressEncodeInto_invalid v h ext

@[solcore_law] theorem abiEncodeBool_all (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p EncodeBool.instantiation EncodeBool.evidence [.bool b]) h
      (bufferResult (wordAllocation h.evm (flagWord b)).1) (wordAllocation h.evm (flagWord b)).2 :=
  (boolAllocationCases ext b h).outcome

@[solcore_law] theorem abiEncodeUint_all (v : Word) (h : Heap) :
    CallOutcome (applyFunction p EncodeUint.instantiation EncodeUint.evidence [uintValue v]) h
      (bufferResult (wordAllocation h.evm v).1) (wordAllocation h.evm v).2 :=
  (uintAllocationCases ext v h).outcome

@[solcore_law] theorem abiEncodeAddress_all (v : Word) (h : Heap) :
    CallOutcome (applyFunction p EncodeAddress.instantiation EncodeAddress.evidence [addressValue v]) h
      (bufferResult (wordAllocation h.evm v).1) (wordAllocation h.evm v).2 :=
  (addressAllocationCases ext v h).outcome

@[solcore_law] theorem abiEncodeBool_law (b : Bool) (h : Heap) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p EncodeBool.instantiation EncodeBool.evidence [.bool b]) h
      (.ok (memBytes (freePtr h.evm))) (wordEncoded h.evm (flagWord b)) := by
  have run := abiEncodeBool_all ext b h
  rw [wordAllocation_fits h.evm (flagWord b) fits] at run
  exact run

@[solcore_law] theorem abiEncodeUint_law (v : Word) (h : Heap) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p EncodeUint.instantiation EncodeUint.evidence [uintValue v]) h
      (.ok (memBytes (freePtr h.evm))) (wordEncoded h.evm v) := by
  have run := abiEncodeUint_all ext v h
  rw [wordAllocation_fits h.evm v fits] at run
  exact run

@[solcore_law] theorem abiEncodeAddress_law (v : Word) (h : Heap) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
    CallOutcome (applyFunction p EncodeAddress.instantiation EncodeAddress.evidence [addressValue v]) h
      (.ok (memBytes (freePtr h.evm))) (wordEncoded h.evm v) := by
  have run := abiEncodeAddress_all ext v h
  rw [wordAllocation_fits h.evm v fits] at run
  exact run

end Solcore.Prove.StdLaws

