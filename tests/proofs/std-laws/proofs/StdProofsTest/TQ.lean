import StdProofs
import Sol.Main

/-! Lane Q's laws in use: the panics, the word helpers, shifts by each amount type, `toWord` and
`absurd` at a project's program. -/

namespace Solcore.Prove.StdProofsTest.TQ
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "B4" => TypeSystem.Ty.nominal Sol.Std.std.bytes4.id []

-- The two commands run at a project's program as at std's.
solcore_absurd at B4 as AbsurdBytes4 in Sol.Main.program
solcore_to_word at B4 using Entry.RepBytes4.member Entry.RepBytes4.encode as ToWordBytes4 in Sol.Main.program

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- `uint256(1) << word(8)` is 256, and `>>` takes it back.
example (h : Heap) :
    CallOutcome (invokeBody p (ShiftByWord.UintShl.body p) ShiftByWord.UintShl.evidence
      [uintValue (Word.ofNatModulo 1), .word (Word.ofNatModulo 8)]) h (.ok (uintValue (Word.ofNatModulo 256))) h.evm := by
  have run := ShiftByWord.UintShl.law ext (Word.ofNatModulo 1) (Word.ofNatModulo 8) h
  rwa [show (Word.ofNatModulo 1).shiftLeft (Word.ofNatModulo 8) = Word.ofNatModulo 256 by decide] at run

example (h : Heap) :
    CallOutcome (invokeBody p (ShiftByUint.UintShr.body p) ShiftByUint.UintShr.evidence
      [uintValue (Word.ofNatModulo 256), uintValue (Word.ofNatModulo 8)]) h (.ok (uintValue (Word.ofNatModulo 1))) h.evm := by
  have run := ShiftByUint.UintShr.law ext (Word.ofNatModulo 256) (Word.ofNatModulo 8) h
  rwa [show (Word.ofNatModulo 256).shiftRight (Word.ofNatModulo 8) = Word.ofNatModulo 1 by decide] at run

-- `uint256(6) ^ uint256(3)` is 5.
example (h : Heap) :
    CallOutcome (invokeBody p (UintBxor.body p) [] [uintValue (Word.ofNatModulo 6), uintValue (Word.ofNatModulo 3)]) h
      (.ok (uintValue (Word.ofNatModulo 5))) h.evm := by
  have run := uintBxor_law ext (Word.ofNatModulo 6) (Word.ofNatModulo 3) h
  rwa [show (Word.ofNatModulo 6).bitXor (Word.ofNatModulo 3) = Word.ofNatModulo 5 by decide] at run

-- `Num.sub` at `uint256` reverts with `Panic(0x11)` below zero.
example (h : Heap) :
    CallOutcome (invokeBody p (NumSub.body p) NumSub.evidence [uintValue Word.zero, uintValue (Word.ofNatModulo 1)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := numSub_law ext Word.zero (Word.ofNatModulo 1) h
  have under : ¬ SubFits Word.zero (Word.ofNatModulo 1) := by decide
  simpa [StdLaws.checkedResult, checkedState, under] using run

-- `out_of_bounds()` reverts with Solidity's `Panic(0x32)` data.
example (h : Heap) :
    CallOutcome (applyFunction p OutOfBounds.instantiation [] []) h
      (.error (.fault (.halted (.revert ([0x4e, 0x48, 0x7b, 0x71] ++ Evm.wordBytes (Word.ofNatModulo 0x32))))))
      (panicState boundsCode h.evm) :=
  outOfBounds_law ext h
end

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

example (h : Heap) :
    CallOutcome (applyFunction p AbsurdBytes4.instantiation [] []) h (.error (.fault (.halted (.revert [])))) h.evm :=
  AbsurdBytes4.law ext h

example (w : Word) (h : Heap) :
    CallOutcome (applyFunction p ToWordBytes4.instantiation ToWordBytes4.evidence [Entry.RepBytes4.encode w]) h
      (.ok (.word w)) h.evm :=
  ToWordBytes4.law ext w h
end

end Solcore.Prove.StdProofsTest.TQ
