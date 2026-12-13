import StdProofs.ABI.Decoding
import StdProofs.ABI.Arguments
import StdProofs.ABIGeneric

/-! The decode nodes' one interface (`ABI/Decode`'s `read` and `reads`) at `(uint256, memory<string>)`:
the pair with a dynamic right half, its `ABITuple` behind an offset word, its `TupleValue`, the
array element of the pair, and `abi_decode` at byte four over the pair. `(uint256, ())` pairs a
unit right half. -/

namespace Solcore.Prove.StdProofsTest.TDecodeRead
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_abi_decode_pair UintDecode MemoryStringDecode using UintAttribs as UintStringDecode
solcore_abi_decode_tuple UintStringDecode from UintMemoryStringAttribs as UintStringTupleDecode
solcore_abi_decode_tuple_value UintMemoryStringAttribs UintStringDecode reading UintStringTupleDecode
  as UintStringValueDecode
solcore_abi_decode_element_pair UintStringDecode from UintAttribs MemoryStringAttribs using UintStringTupleDecode
  as UintStringElementDecode
solcore_abi_arguments UintStringDecode as ArgsUintString
solcore_abi_arguments UintStringValueDecode as ArgsUintStringValue
solcore_abi_decode_pair UintDecode UnitDecode using UintAttribs as UintUnitDecode

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- The pair reads its left word, then the string behind the offset word past it, from the same
state: the string's copy is the state after. -/
example (ptr off : Word) (h : Heap) (fits : UintStringDecode.fits h.evm ptr off) :
    CallOutcome (invokeBody p (UintStringDecode.body p) UintStringDecode.evidence
        [decoderValue UintStringDecode.type ptr, .word off]) h
      (UintStringDecode.read h.evm ptr off).1 (UintStringDecode.read h.evm ptr off).2 :=
  UintStringDecode.reads ext ptr off h fits

example (s : Evm.State) (ptr off : Word) :
    UintStringDecode.read s ptr off =
      (.ok (.product (uintValue (wordAt s (ptr.val + off.val)))
        (Tactic.storageRef Sol.Std.std.memory.id (.constructor (.builtin .string)) (freePtr s))),
        bytesLikeDecodeState ptr (off.add UintAttribs.width) s) := rfl

/-- The dynamic tuple reads its content at the offset word's target. -/
example (s : Evm.State) (ptr off : Word) :
    UintStringTupleDecode.read s ptr off =
      UintStringDecode.read s (ptr.add (Evm.calldataload (ptr.add off) s)) Word.zero := rfl

example (ptr off : Word) (h : Heap) (fits : UintStringValueDecode.fits h.evm ptr off) :
    CallOutcome (invokeBody p (UintStringValueDecode.body p) UintStringValueDecode.evidence
        [decoderValue UintStringValueDecode.type ptr, .word off]) h
      (UintStringValueDecode.read h.evm ptr off).1 (UintStringValueDecode.read h.evm ptr off).2 :=
  UintStringValueDecode.reads ext ptr off h fits

example (ptr off : Word) (h : Heap) (fits : UintStringElementDecode.fits h.evm ptr off) :
    CallOutcome (invokeBody p (UintStringElementDecode.body p) UintStringElementDecode.evidence
        [decoderValue UintStringElementDecode.type ptr, .word off]) h
      (UintStringElementDecode.read h.evm ptr off).1 (UintStringElementDecode.read h.evm ptr off).2 :=
  UintStringElementDecode.reads ext ptr off h fits

example (args reader : Value) (h : Heap) (fits : UintStringDecode.fits h.evm (Word.ofNatModulo 4) Word.zero) :
    CallOutcome (applyFunction p ArgsUintString.instantiation ArgsUintString.evidence
        [calldataAt (Word.ofNatModulo 4), args, reader]) h
      (UintStringDecode.read h.evm (Word.ofNatModulo 4) Word.zero).1
      (UintStringDecode.read h.evm (Word.ofNatModulo 4) Word.zero).2 :=
  ArgsUintString.reads ext args reader h fits

/-- The static pair keeps its `FlatArgs` law. -/
example (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + UintUnitDecode.shape.width ≤ (Evm.calldatasize h.evm).val) :
    let val := UintUnitDecode.shape.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (UintUnitDecode.body p) UintUnitDecode.evidence
        [decoderValue UintUnitDecode.type ptr, .word off]) h (decodedResult val) (decodedState val h.evm) :=
  UintUnitDecode.model ext ptr off h bound

end

end Solcore.Prove.StdProofsTest.TDecodeRead
