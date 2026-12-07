import Solcore.Prove.Std.Laws.Panic
import Solcore.Prove.Std.Laws.Derive

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.and.definition as AndBool
solcore_word_rep Sol.Std.signed.«impl#Typedef<int8,word>» as RepInt8 using (wrapped Sol.Std.signed.int8.id)
solcore_prepare Sol.Std.std.checkedIntegerWord.definition as CheckedIntegerWord
solcore_prepare Sol.Std.signed.«impl#Int<int8>».fromInteger.definition as Int8FromInteger

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_law (a b : Bool) (h : Heap) :
    CallOutcome (applyFunction p AndBool.instantiation [] [.bool a, .bool b]) h (.ok (.bool (a && b))) h.evm := by
  cases a <;> cases b <;> solcore_run AndBool

@[solcore_law] theorem checkedIntegerWord_law (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p CheckedIntegerWord.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run CheckedIntegerWord [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

@[solcore_law] theorem checkedIntegerWord_overflow (n lo hi : Int) (h : Heap) (out : n < lo ∨ hi < n) :
    CallOutcome (applyFunction p CheckedIntegerWord.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.error (.fault (.halted (.revert (panicBytes (Word.ofNatModulo 0x11))))))
      (panicState (Word.ofNatModulo 0x11) h.evm) := by
  by_cases below : n < lo
  · solcore_run CheckedIntegerWord [below]
  · solcore_run CheckedIntegerWord [below, out.resolve_left below]

@[solcore_law] theorem int8_fromInteger_law (n : Int) (h : Heap) (lo : -128 ≤ n) (hi : n ≤ 127) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (wrapped Sol.Std.signed.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [lo, hi, wrapped]

@[solcore_law] theorem int8_fromInteger_overflow (n : Int) (h : Heap) (out : n < -128 ∨ 127 < n) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.error (.fault (.halted (.revert (panicBytes (Word.ofNatModulo 0x11))))))
      (panicState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run Int8FromInteger [out]

theorem int8_fromInteger_returns (n : Int) (s : Evm.State) (lo : -128 ≤ n) (hi : n ≤ 127) :
    Returns p (Int8FromInteger.body p) [] [.integer n] s
      (wrapped Sol.Std.signed.int8.id (Word.ofIntModulo n)) s := by
  solcore_result Int8FromInteger

theorem int8_fromInteger_reverts (n : Int) (s : Evm.State) (out : n < -128 ∨ 127 < n) :
    Reverts p (Int8FromInteger.body p) [] [.integer n] s (panicBytes (Word.ofNatModulo 0x11)) := by
  solcore_result Int8FromInteger

omit ext in
/-- Ordinary dispatch requires a declared trait. The source judgment for literals
is `FromIntegerMethodSelected`, which supplies this builtin method's body directly. -/
theorem int8_fromInteger_entry (p : Program) :
    methodEntry? p Sol.Std.signed.«impl#Int<int8>».signature.head
      Sol.Std.signed.«impl#Int<int8>».id "fromInteger" = none := rfl

end Solcore.Prove.StdLaws
