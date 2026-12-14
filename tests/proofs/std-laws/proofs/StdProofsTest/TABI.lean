import StdProofs.ABI.Attribs
import StdProofs.ABI.Words
import StdProofs.ABI.Encoding
import StdProofs.ABI.Decoding

/-! Plan T, lane A: `ABIAttribs` composed at nested types, the one-word codecs, encoders composed at
nested types, calldata arrays' head checks, decoders composed at `ABIElement`, and `memory<string>`
decoded from calldata, also inside `memory<ABITuple<…>>`. -/

namespace Solcore.Prove.StdProofsTest.TABI
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence)

-- `((uint256, bool), string)`: a pair whose head is the static tuple `(uint256, bool)` (its element
-- node `UintBoolElement`, two words in place), its tuple, and that in memory.
solcore_abi_attribs_pair UintBoolAttribs StringAttribs head UintBoolElement as NestedAttribs
solcore_abi_attribs_tuple NestedAttribs as NestedTuple
solcore_abi_attribs_memory NestedTuple as MemoryNestedTuple
-- A sum of a static pair and `bool`, and a sum with a dynamic branch inside a static pair.
solcore_abi_attribs_sum UintBoolAttribs BoolAttribs as PairBoolSum
solcore_abi_attribs_pair UintAttribs UintStringSum as UintSumAttribs
solcore_abi_attribs_tuple_value NestedAttribs using NestedTuple as NestedValue
solcore_abi_element_pair UintBoolAttribs StringAttribs using NestedTuple as NestedElement
solcore_abi_attribs_calldata Bytes32DynArrayAttribs as CalldataBytes32DynArray

-- Encoders compose at a project's type: `((uint256, bool), memory<string>)`, its head through the
-- element encoder of the pair `(uint256, bool)` (its `ABITuple`), and its tuple.
solcore_abi_attribs_pair UintBoolAttribs MemoryStringAttribs head UintBoolElement as NestedMemoryAttribs
solcore_abi_attribs_tuple NestedMemoryAttribs as NestedMemoryTuple
solcore_abi_encode_element_pair UintBoolEnc using UintBoolTupleEnc from UintBoolElement as UintBoolElementEnc
solcore_abi_encode_pair UintBoolEnc MemoryStringEnc head UintBoolElementEnc from NestedMemoryAttribs as NestedMemoryEnc
solcore_abi_encode_tuple NestedMemoryEnc from NestedMemoryTuple as NestedMemoryTupleEnc

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- A dynamic tuple has a one-word head, its static part two words.
example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (NestedTuple.Head.body p) NestedTuple.Head.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 32))) h.evm := NestedTuple.Head.law ext proxy h

example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (UintBoolTuple.Head.body p) UintBoolTuple.Head.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 64))) h.evm := UintBoolTuple.Head.law ext proxy h

example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (MemoryNestedTuple.Static.body p) MemoryNestedTuple.Static.evidence [proxy]) h
      (.ok (.bool false)) h.evm := MemoryNestedTuple.Static.law ext proxy h

-- A static sum: the tag and the wider branch, `32 + max 64 32`.
example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (PairBoolSum.Head.body p) PairBoolSum.Head.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 96))) h.evm := PairBoolSum.Head.law ext proxy h

-- A dynamic sum is one offset word, so the pair beside a `uint256` has a two-word head.
example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (UintSumAttribs.Head.body p) UintSumAttribs.Head.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 64))) h.evm := UintSumAttribs.Head.law ext proxy h

example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (NestedElement.Head.body p) NestedElement.Head.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 32))) h.evm := NestedElement.Head.law ext proxy h

example (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (NestedValue.Static.body p) NestedValue.Static.evidence [proxy]) h
      (.ok (.bool false)) h.evm := NestedValue.Static.law ext proxy h

-- `bytes4` on the wire is shifted up: `0x12345678` becomes the word's top four bytes.
example (base off : Word) (tail : Value) (h : Heap) (fits : (base.add off).val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (Bytes4Into.body p) [] [bytes4Value (Word.ofNatModulo 0x12345678), .word base, .word off, tail]) h
      (.ok tail) (UnitABI.storeAt h.evm (base.add off).val
        (Word.ofNatModulo (0x12345678 * 2^224))) := by
  have law := bytes4EncodeInto_law ext (Word.ofNatModulo 0x12345678) base off tail h fits
  have wire : bytes4Wire (Word.ofNatModulo 0x12345678) = Word.ofNatModulo (0x12345678 * 2^224) := by decide
  rwa [wire] at law

-- A `bool` head word of 2 reverts with `DirtyHigherBitsForBool()`.
example (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (two : wordAt h.evm (ptr.val + off.val) = Word.ofNatModulo 2) :
    CallOutcome (invokeBody p (BoolDecode.body p) BoolDecode.evidence [decoderValue boolTy ptr, .word off]) h
      (.error (.fault (.halted (.revert [0x05, 0x57, 0xdb, 0xbf])))) (errorState dirtyBool h.evm) := by
  have law := BoolDecode.law ext ptr off h bound
  have bytes : errorBytes dirtyBool = [0x05, 0x57, 0xdb, 0xbf] := by decide +kernel
  have dirty : ¬ BoolClean (Word.ofNatModulo 2) := by decide
  simpa only [two, guardedResult, guardedState, decide_eq_false dirty, bytes, Bool.false_eq_true, if_false] using law

-- A static tuple encodes in place: `uint256` at the head, `bool` one word on.
example (w base off tail : Word) (b : Bool) (s : Evm.State) :
    UintBoolTupleEnc.run (w, b) base off tail s =
      (tail, UnitABI.storeAt (UnitABI.storeAt s (base.add off).val w)
        (base.add (off.add (Word.ofNatModulo 32))).val (flagWord b)) := rfl

-- A dynamic tuple writes its offset at the head and encodes at `tail`, its own tail two words on.
example (w src base off tail : Word) (s : Evm.State) :
    UintMemoryStringTupleEnc.run (w, src) base off tail s =
      bytesLikeRun src tail (Word.zero.add (Word.ofNatModulo 32)) (tail.add (Word.ofNatModulo 64))
        (UnitABI.storeAt (UnitABI.storeAt s (base.add off).val (tail.sub base)) (tail.add Word.zero).val w) := rfl

-- Its law, from the command.
example (x : NestedMemoryTupleEnc.Val) (base off tail : Word) (h : Heap)
    (fits : NestedMemoryTupleEnc.fits x base off tail h.evm) :
    CallOutcome (invokeBody p (NestedMemoryTupleEnc.body p) NestedMemoryTupleEnc.evidence
      [NestedMemoryTupleEnc.value x, .word base, .word off, .word tail]) h
      (.ok (.word (NestedMemoryTupleEnc.run x base off tail h.evm).1)) (NestedMemoryTupleEnc.run x base off tail h.evm).2 :=
  NestedMemoryTupleEnc.law ext x base off tail h fits

-- An array head whose `length * 32` wraps a word reverts with `truncatedSelector`.
example (ptr : Word) (h : Heap) :
    CallOutcome (applyFunction p CheckArrayHead.instantiation CheckArrayHead.evidence
      [calldataReader ptr, .word Word.maximum, .word (Word.ofNatModulo 32)]) h
      (selectorFault truncatedSelector) (selectorState truncatedSelector h.evm) :=
  checkArrayHead_wraps ext ptr Word.maximum (Word.ofNatModulo 32) h (by decide) (by decide)

-- `ABIElement<(address, uint256)>` opens the pair's `ABITuple` in place: the pair, or a dirty
-- address's revert.
example (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + AddressUintElementDecode.shape.width ≤ (Evm.calldatasize h.evm).val) :
    let val := AddressUintElementDecode.shape.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (AddressUintElementDecode.body p) AddressUintElementDecode.evidence
      [decoderValue AddressUintElementDecode.type ptr, .word off]) h (decodedResult val) (decodedState val h.evm) :=
  AddressUintElementDecode.model ext ptr off h bound

-- A `string` argument decodes to a fresh memory string at the free pointer.
example (ptr off : Word) (h : Heap) (ok : BytesLikeDecodes ptr off h.evm) :
    CallOutcome (invokeBody p (MemoryStringDecode.body p) MemoryStringDecode.evidence
      [decoderValue (TypeSystem.Ty.application
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))) ptr,
       .word off]) h
      (.ok (Tactic.storageRef Sol.Std.std.memory.id
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))
        (freePtr h.evm)))
      (bytesLikeDecodeState ptr off h.evm) :=
  MemoryStringDecode.law ext ptr off h ok

-- Three bytes and their length word take 35 bytes, allocated as 64.
example : roundUp32 (Word.ofNatModulo 35) = Word.ofNatModulo 64 := by decide

-- `memory<ABITuple<string>>` follows the offset word at the head and decodes the string behind it.
example (ptr off : Word) (h : Heap)
    (head : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (tail : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (ok : BytesLikeDecodes (ptr.add (Evm.calldataload (ptr.add off) h.evm)) Word.zero h.evm) :
    CallOutcome (invokeBody p (MemoryStringTupleDecode.body p) MemoryStringTupleDecode.evidence
      [decoderValue (TypeSystem.Ty.application
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
        (TypeSystem.Ty.application
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.ABITuple.id))
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)))) ptr,
       .word off]) h
      (.ok (Tactic.storageRef Sol.Std.std.memory.id
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))
        (freePtr h.evm)))
      (bytesLikeDecodeState (ptr.add (Evm.calldataload (ptr.add off) h.evm)) Word.zero h.evm) :=
  MemoryStringTupleDecode.law ext ptr off h head tail ok

end Solcore.Prove.StdProofsTest.TABI
