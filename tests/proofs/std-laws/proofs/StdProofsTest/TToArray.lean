import StdProofs

/-! Plan U, lane Q: `toArray` over a slice of a calldata array of `uint256`: the copy holds the
elements, a length past `arrayLimit` or an array that would wrap memory's end panics before the
loop, and the command runs in a project as in std's proofs. -/

namespace Solcore.Prove.StdProofsTest.TToArray
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

-- The command run in a project, at the same types as std's instance.
solcore_to_array UintCalldataSlice, UintCalldata.Lookup at UintCalldata.decoderType, uintTy
  using uintValue, memTypedefUint,
    (Tactic.implEvidence Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».signature
      [uintTy, uintTy, uintTy] [UintElement.member, UintCalldata.elemMember, memTypedefUint]), Uint
  as ProjectToArray

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- A slice of `uint256`s copies into a new array at the free pointer that holds them. -/
example (base : Value) (start n : Word) (xs : List Word) (h : Heap)
    (count : xs.length = n.val) (calldata : h.evm.call.calldata.length < wordModulus)
    (short : n < arrayLimit) (fits : AddFits (freePtr h.evm) (arraySize n))
    (get : ∀ (i : Word) (_lt : i.val < xs.length) (cells : List Cell) (s : Evm.State), s.call = h.evm.call →
      CallOutcome (invokeBody p (UintCalldata.Lookup.body p) UintCalldata.Lookup.evidence
        [.product base (uintValue (start.add i))]) ⟨cells, s⟩ (.ok (uintValue xs[i.val])) s) :
    ∃ s, CallOutcome (applyFunction p UintCalldataToArray.instantiation UintCalldataToArray.evidence
        [sliceValue UintCalldata.decoderType base start n]) h (.ok (memArray uintTy (freePtr h.evm))) s ∧
      HoldsWords s.memory (freePtr h.evm) xs :=
  ⟨_, UintCalldataToArray.law ext base start n xs h count calldata short fits get,
    copyPrefix_newArray_holds n h.evm xs count short fits⟩

/-- The project's copy of the command gives the same law. -/
example (base : Value) (start n : Word) (xs : List Word) (h : Heap)
    (count : xs.length = n.val) (calldata : h.evm.call.calldata.length < wordModulus)
    (short : n < arrayLimit) (fits : AddFits (freePtr h.evm) (arraySize n))
    (get : ∀ (i : Word) (_lt : i.val < xs.length) (cells : List Cell) (s : Evm.State), s.call = h.evm.call →
      CallOutcome (invokeBody p (UintCalldata.Lookup.body p) UintCalldata.Lookup.evidence
        [.product base (uintValue (start.add i))]) ⟨cells, s⟩ (.ok (uintValue xs[i.val])) s) :
    CallOutcome (applyFunction p ProjectToArray.instantiation ProjectToArray.evidence
        [sliceValue UintCalldata.decoderType base start n]) h (.ok (memArray uintTy (freePtr h.evm)))
      (copyPrefix (newArrayState true true n h.evm) (freePtr h.evm) xs n.val) :=
  ProjectToArray.law ext base start n xs h count calldata short fits get

/-- A slice of `arrayLimit` elements is too long: `Panic(0x41)` before the loop. -/
example (base : Value) (start : Word) (h : Heap) (calldata : h.evm.call.calldata.length < wordModulus) :
    CallOutcome (applyFunction p UintCalldataToArray.instantiation UintCalldataToArray.evidence
        [sliceValue UintCalldata.decoderType base start arrayLimit]) h
      (.error (.fault (.halted (.revert (panicBytes allocationCode))))) (panicState allocationCode h.evm) :=
  UintCalldataToArray.long ext base start arrayLimit h calldata (Fin.lt_irrefl _)

/-- An array that would wrap memory's end panics too. -/
example (base : Value) (start n : Word) (h : Heap) (calldata : h.evm.call.calldata.length < wordModulus)
    (short : n < arrayLimit) (wraps : ¬ AddFits (freePtr h.evm) (arraySize n)) :
    CallOutcome (applyFunction p UintCalldataToArray.instantiation UintCalldataToArray.evidence
        [sliceValue UintCalldata.decoderType base start n]) h
      (.error (.fault (.halted (.revert (panicBytes allocationCode))))) (panicState allocationCode (grow h.evm 96)) :=
  UintCalldataToArray.wraps ext base start n h calldata short wraps

#print axioms UintCalldataToArray.law
#print axioms UintCalldataToArray.Loop.law
#print axioms UintCalldataToArray.long
#print axioms UintCalldataToArray.wraps
#print axioms copyPrefix_newArray_holds
end Solcore.Prove.StdProofsTest.TToArray
