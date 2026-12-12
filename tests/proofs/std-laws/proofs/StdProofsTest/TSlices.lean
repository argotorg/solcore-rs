import StdProofs

/-! Plan T, lane Q: slices of a calldata array, at a project's base type too: `a[1:3]`'s length,
a reversed or too long range, and an index past the slice. -/

namespace Solcore.Prove.StdProofsTest.TSlices
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

-- The command runs at another base: a calldata array of `address`.
solcore_slices AddressCalldata.decoderType => addressTy
  length (Tactic.implEvidence Sol.Std.std.«impl#Length<calldata(array($0))>».signature [addressTy] []) AddressCalldataArray.Length
  lookup (Tactic.implEvidence Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».signature [addressTy, addressTy, uintTy]
    [AddressElement.member, AddressCalldata.elemMember, memTypedefUint]) AddressCalldata.Lookup as AddressCalldataSlice

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- `a[1:3]` of an array of length 5 is the view (a, 1, 2), and its length is 2.
example (ptr : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (five : Evm.calldataload ptr h.evm = Word.ofNatModulo 5) :
    CallOutcome (applyFunction p UintCalldataSlice.Range.instantiation UintCalldataSlice.Range.evidence
      [calldataArray uintTy ptr, uintValue (Word.ofNatModulo 1), uintValue (Word.ofNatModulo 3)]) h
      (.ok (sliceValue UintCalldata.decoderType (calldataArray uintTy ptr) (Word.ofNatModulo 1) (Word.ofNatModulo 2)))
      h.evm := by
  have len (cells : List Cell) := UintCalldataArray.Length.law ext ptr ⟨cells, h.evm⟩ lenIn
  simp only [five] at len
  have law := UintCalldataSlice.Range.law ext (calldataArray uintTy ptr) (Word.ofNatModulo 5)
    (Word.ofNatModulo 1) (Word.ofNatModulo 3) h len (by decide) (by decide)
  have two : (Word.ofNatModulo 3).sub (Word.ofNatModulo 1) = Word.ofNatModulo 2 := by decide
  rwa [two] at law

example (ptr : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintCalldataSlice.Length.body p) []
      [sliceValue UintCalldata.decoderType (calldataArray uintTy ptr) (Word.ofNatModulo 1) (Word.ofNatModulo 2)]) h
      (.ok (uintValue (Word.ofNatModulo 2))) h.evm :=
  UintCalldataSlice.Length.law ext _ _ _ h

-- `a[3:1]` panics with `0x32`.
example (base : Value) (h : Heap) :
    CallOutcome (applyFunction p AddressCalldataSlice.Range.instantiation AddressCalldataSlice.Range.evidence
      [base, uintValue (Word.ofNatModulo 3), uintValue (Word.ofNatModulo 1)]) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) :=
  AddressCalldataSlice.Range.reversed ext base _ _ h (by decide)

-- `a[:]` is the whole array, and an index at the slice's length panics.
example (ptr : Word) (h : Heap) (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (applyFunction p UintCalldataSlice.All.instantiation UintCalldataSlice.All.evidence
      [calldataArray uintTy ptr]) h
      (.ok (sliceValue UintCalldata.decoderType (calldataArray uintTy ptr) Word.zero (Evm.calldataload ptr h.evm))) h.evm :=
  UintCalldataSlice.All.law ext _ _ h (fun cells => UintCalldataArray.Length.law ext ptr ⟨cells, h.evm⟩ lenIn)

example (base : Value) (start len : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintCalldataSlice.Lookup.body p) UintCalldataSlice.Lookup.evidence
      [.product (sliceValue UintCalldata.decoderType base start len) (uintValue len)]) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) :=
  UintCalldataSlice.Lookup.outside ext base start len len h (Fin.le_refl len)

end Solcore.Prove.StdProofsTest.TSlices
