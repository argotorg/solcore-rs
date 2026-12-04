import Solcore.Prove.Std.Laws.Panic
import Solcore.Prove.Std.Laws.Derive

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.and.definition as AndBool
solcore_word_rep Sol.Std.signed.«impl#Typedef<int8,word>» as RepInt8 using (wrapped Sol.Std.signed.int8.id)
solcore_prepare Sol.Std.std.checkedIntegerWord.definition as CheckedIntegerWord

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_law (a b : Bool) (h : Heap) :
    CallOutcome (applyFunction p AndBool.instantiation [] [.bool a, .bool b]) h (.ok (.bool (a && b))) h.evm := by
  cases a <;> cases b <;> solcore_run AndBool

@[solcore_law] theorem checkedIntegerWord_law (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p CheckedIntegerWord.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run CheckedIntegerWord [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

omit ext in
/-- The loaded fromInteger belongs to the builtin Int trait. Method dispatch currently
has no entry for that trait, even when the impl and its body are both present. -/
theorem int8_fromInteger_entry (p : Program) :
    methodEntry? p Sol.Std.signed.«impl#Int<int8>».signature.head
      Sol.Std.signed.«impl#Int<int8>».id "fromInteger" = none := rfl

end Solcore.Prove.StdLaws
