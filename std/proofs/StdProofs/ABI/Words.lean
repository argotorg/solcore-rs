import StdProofs.ABI.Encode
import StdProofs.ABI.Decode
import StdProofs.Events
import StdProofs.EntryWire
import StdProofs.Pure

/-! One-word ABI values beyond `uint256`, `address` and `bool`'s encoders: `bytes32` and `bytes4`
encode into the head (`ABI/Encode`'s `solcore_abi_word_encoder`), and `bytes32`, `bytes4` and `bool`
decode from calldata (`ABI/Decode`'s `solcore_abi_word_decode`): `bytes4` and `bool` revert on a
dirty word. `RepBytes4` comes from `EntryWire`. -/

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

solcore_abi_word_encoder Bytes32Into for Sol.Std.std.«impl#ABIEncode<bytes32>» at (w : Word)
  giving (bytes32Value w) via (RepBytes32.encode w) storing w
  named bytes32EncodeInto_law, bytes32EncodeInto_invalid
solcore_abi_word_encoder Bytes4Into for Sol.Std.std.«impl#ABIEncode<bytes4>» at (w : Word)
  giving (bytes4Value w) via (Entry.RepBytes4.encode w) storing (bytes4Wire w)
  computing (w.shiftLeft (Word.ofNatModulo 224)) using [bytes4Wire]
  named bytes4EncodeInto_law, bytes4EncodeInto_invalid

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

solcore_abi_word_decode Bytes32Decode at abiBytes32Ty reading Bytes32Reader giving bytes32Value
  using [bytes32Value, RepBytes32.encode]
solcore_abi_word_decode Bytes4Decode at bytes4Ty reading Bytes4Reader checking Bytes4Padded reverting dirtyBytes4
  giving fun raw => wrapped Sol.Std.std.bytes4.id (raw.shiftRight (Word.ofNatModulo 224))
solcore_abi_word_decode BoolDecode at boolTy reading BoolReader checking BoolClean reverting dirtyBool
  giving fun raw => .bool (decide (raw ≠ Word.zero))

end Solcore.Prove.StdLaws
