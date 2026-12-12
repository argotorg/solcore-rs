import StdProofs.ABI.Arrays

/-! Plan U, lane A2: `memory<uint256[]>` decoded from calldata and encoded back. An array of two
words in calldata decodes to an array at the free pointer that holds them (`UintArrayDecode.law`,
`decodeArrayState_holds`), and `encodeInto` of that array writes its length and both words and
returns the tail after them (`UintArrayEnc.holds`). -/

namespace Solcore.Prove.StdProofsTest.TABIArrays
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- Two words `a`, `b` in calldata as an array at head `ptr + off`, decoded, and then encoded at
`tail`, apart from the decoded array: the encoding holds `a`, `b` after its length word. -/
theorem roundTrip (ptr off : Word) (h : Heap) (a b : Word) (ok : DecodeArrayFits ptr off h.evm)
    (two : calldataWords ptr off h.evm = [a, b]) (base at_ tail : Word) (cells : List Cell)
    (head : (base.add at_).val + 32 ≤ wordModulus) (room : tail.val + 96 < wordModulus)
    (apart : (freePtr h.evm).val + 96 ≤ tail.val ∨ tail.val + 96 ≤ (freePtr h.evm).val)
    (headApart : (base.add at_).val + 32 ≤ (freePtr h.evm).val ∨
      (freePtr h.evm).val + 96 ≤ (base.add at_).val) :
    CallOutcome (invokeBody p (UintArrayDecode.body p) UintArrayDecode.evidence
        [decoderValue (memArrayTy uintTy) ptr, .word off]) h
        (.ok (memArray uintTy (freePtr h.evm))) (decodeArrayState ptr off h.evm) ∧
      ∃ (out : Word) (t : Evm.State),
        CallOutcome (invokeBody p (UintArrayEnc.body p) UintArrayEnc.evidence
          [memArray uintTy (freePtr h.evm), .word base, .word at_, .word tail])
          ⟨cells, decodeArrayState ptr off h.evm⟩ (.ok (.word out)) t ∧
        out.val = tail.val + 96 ∧ HoldsWords t.memory tail [a, b] := by
  have holds := decodeArrayState_holds ptr off h.evm ok
  rw [two] at holds
  obtain ⟨fits, ends, wrote⟩ := encodeArray_words id [a, b] (freePtr h.evm) base at_ tail
    (decodeArrayState ptr off h.evm) holds head
    (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
  refine ⟨UintArrayDecode.law ext ptr off h ok, _, _,
    UintArrayEnc.holds ext (freePtr h.evm) base at_ tail [a, b] ⟨cells, _⟩ holds fits, ?_, ?_⟩
  -- `UintEnc`'s run and width are `wordRun id` and `32` by definition, and `map id` is the list.
  · exact ends
  · exact wrote

end Solcore.Prove.StdProofsTest.TABIArrays
