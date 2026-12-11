import StdProofs.ABI.Encode
import StdProofs.ABI.Decode
import StdProofs.Events
import StdProofs.EntryWire
import StdProofs.Pure

/-! One-word ABI values beyond `uint256`, `address` and `bool`'s encoders: `bytes32` and `bytes4`
encode into the head, and `bytes32`, `bytes4` and `bool` decode from calldata with their reverts. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary wrapped)

solcore_data bytes32Value : Word → Value := wrapped Sol.Std.std.bytes32.id
scoped notation "abiBytes32Ty" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id)
scoped notation "boolTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
scoped notation "bytes4Ty" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes4.id)

/-- `bytes4` is left-aligned on the wire: its word shifted up by 224 bits. -/
def bytes4Wire (w : Word) : Word := w.shiftLeft (Word.ofNatModulo 224)

/-- A `bytes4` head word is clean when its low 224 bits are zero. -/
abbrev Bytes4Padded (w : Word) : Prop := w.shiftLeft (Word.ofNatModulo 32) = Word.zero

/-- A `bool` head word is clean when it is 0 or 1. -/
abbrev BoolClean (w : Word) : Prop := w ≤ Word.ofNatModulo 1

def dirtyBool : Word := Word.ofNatModulo 0x0557dbbf

solcore_prepare Sol.Std.std.«impl#ABIEncode<bytes32>».encodeInto.definition as Bytes32Into
solcore_prepare Sol.Std.std.«impl#ABIEncode<bytes4>».encodeInto.definition as Bytes4Into
solcore_data Bytes32Into.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<bytes32>».signature [] []
solcore_data Bytes4Into.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIEncode<bytes4>».signature [] []

solcore_abi_reader abiBytes32Ty as Bytes32Reader
solcore_abi_reader bytes4Ty as Bytes4Reader
solcore_abi_reader boolTy as BoolReader

solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes32,$0),bytes32>».decode.definition as Bytes32Decode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes4,$0),bytes4>».decode.definition as Bytes4Decode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(bool,$0),bool>».decode.definition as BoolDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_data Bytes32Decode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes32,$0),bytes32>».signature [calldataReaderTy] [readerMember]
solcore_data Bytes4Decode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes4,$0),bytes4>».signature [calldataReaderTy] [readerMember]
solcore_data BoolDecode.member : TraitEvidence :=
  discharge Sol.Std.std.«impl#ABIDecode<ABIDecoder(bool,$0),bool>».signature [calldataReaderTy] [readerMember]


private theorem bounds {ptr off last : Word} (bound : ptr.val + off.val + 32 ≤ last.val) :
    ptr.val + off.val ≤ last.val ∧ (ptr.add off).val + 32 ≤ last.val := by
  have := last.isLt
  rw [cursor_add_val ptr off (by omega)]
  omega

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem bytes32EncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (Bytes32Into.body p) [] [bytes32Value w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val w) := by
  have store (h : Heap) := mstore_law ext (base.add off) w h fits
  rw [show bytes32Value w = RepBytes32.encode w from rfl]
  solcore_run Bytes32Into

@[solcore_law] theorem bytes32EncodeInto_invalid (w base off : Word) (tail : Value) (h : Heap)
    (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (Bytes32Into.body p) [] [bytes32Value w, .word base, .word off, tail]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have store (h : Heap) := mstore_invalid ext (base.add off) w h bad
  rw [show bytes32Value w = RepBytes32.encode w from rfl]
  solcore_run Bytes32Into

@[solcore_law] theorem bytes4EncodeInto_law (w base off : Word) (tail : Value) (h : Heap)
    (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (Bytes4Into.body p) [] [bytes4Value w, .word base, .word off, tail]) h
      (.ok tail) (storeAt h.evm (base.add off).val (bytes4Wire w)) := by
  have store (h : Heap) := mstore_law ext (base.add off) (w.shiftLeft (Word.ofNatModulo 224)) h fits
  rw [show bytes4Value w = Entry.RepBytes4.encode w from rfl]
  solcore_run Bytes4Into [bytes4Wire]

@[solcore_law] theorem bytes4EncodeInto_invalid (w base off : Word) (tail : Value) (h : Heap)
    (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (Bytes4Into.body p) [] [bytes4Value w, .word base, .word off, tail]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have store (h : Heap) := mstore_invalid ext (base.add off) (w.shiftLeft (Word.ofNatModulo 224)) h bad
  rw [show bytes4Value w = Entry.RepBytes4.encode w from rfl]
  solcore_run Bytes4Into [bytes4Wire]

@[solcore_law] theorem Bytes32Decode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (Bytes32Decode.body p) Bytes32Decode.evidence [decoderValue abiBytes32Ty ptr, .word off]) h
      (.ok (bytes32Value (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  obtain ⟨a,b⟩ := bounds bound
  have step (cells : List Cell) := Bytes32Reader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := Bytes32Reader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  solcore_run Bytes32Decode [wordAt, bytes32Value, RepBytes32.encode]

@[solcore_law] theorem Bytes4Decode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    let raw := wordAt h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (Bytes4Decode.body p) Bytes4Decode.evidence [decoderValue bytes4Ty ptr, .word off]) h
      (guardedResult (decide (Bytes4Padded raw))
        (wrapped Sol.Std.std.bytes4.id (raw.shiftRight (Word.ofNatModulo 224))) dirtyBytes4)
      (guardedState (decide (Bytes4Padded raw)) dirtyBytes4 h.evm) := by
  dsimp only
  obtain ⟨a,b⟩ := bounds bound
  have step (cells : List Cell) := Bytes4Reader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := Bytes4Reader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  have atWord : wordAt h.evm (ptr.val + off.val) = Evm.calldataload (ptr.add off) h.evm := rfl
  by_cases clean : Bytes4Padded (Evm.calldataload (ptr.add off) h.evm)
  · solcore_run Bytes4Decode [atWord, clean, guardedResult, guardedState, dirtyBytes4]
  · solcore_run Bytes4Decode [atWord, clean, guardedResult, guardedState, dirtyBytes4]

@[solcore_law] theorem BoolDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    let raw := wordAt h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (BoolDecode.body p) BoolDecode.evidence [decoderValue boolTy ptr, .word off]) h
      (guardedResult (decide (BoolClean raw)) (.bool (decide (raw ≠ Word.zero))) dirtyBool)
      (guardedState (decide (BoolClean raw)) dirtyBool h.evm) := by
  dsimp only
  obtain ⟨a,b⟩ := bounds bound
  have step (cells : List Cell) := BoolReader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := BoolReader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  have atWord : wordAt h.evm (ptr.val + off.val) = Evm.calldataload (ptr.add off) h.evm := rfl
  by_cases clean : BoolClean (Evm.calldataload (ptr.add off) h.evm)
  · solcore_run BoolDecode [atWord, clean, guardedResult, guardedState, dirtyBool]
  · solcore_run BoolDecode [atWord, clean, guardedResult, guardedState, dirtyBool]

end

end Solcore.Prove.StdLaws
