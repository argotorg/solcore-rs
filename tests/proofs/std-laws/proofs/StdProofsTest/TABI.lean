import StdProofs.ABI.Attribs
import StdProofs.ABI.Words

/-! Plan T, lane A: `ABIAttribs` composed at nested types and the one-word codecs. -/

namespace Solcore.Prove.StdProofsTest.TABI
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (discharge)

-- `((uint256, bool), string)`: a dynamic pair nested in a pair, its tuple, and that in memory.
solcore_abi_attribs_pair UintBoolAttribs StringAttribs as NestedAttribs
solcore_abi_attribs_tuple NestedAttribs as NestedTuple
solcore_abi_attribs_memory NestedTuple as MemoryNestedTuple
-- A sum of a static pair and `bool`, and a sum with a dynamic branch inside a static pair.
solcore_abi_attribs_sum UintBoolAttribs BoolAttribs as PairBoolSum
solcore_abi_attribs_pair UintAttribs UintStringSum as UintSumAttribs
solcore_abi_attribs_tuple_value NestedAttribs using NestedTuple as NestedValue
solcore_abi_element_pair UintBoolAttribs StringAttribs using NestedTuple as NestedElement
solcore_abi_attribs_calldata Bytes32DynArrayAttribs as CalldataBytes32DynArray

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

end Solcore.Prove.StdProofsTest.TABI
