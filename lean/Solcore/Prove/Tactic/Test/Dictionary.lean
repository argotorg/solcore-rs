import Solcore.Prove.Tactic.Test.Fixture

/-! Impl methods over the fixture: one at no type arguments, and a generic impl's method at a type
with the dictionary its `where` clause asks for, run directly on a `Returns` goal. -/
namespace Solcore.Prove.Tactic.Test.Dictionary
open Fixture SourceSemantics Dynamic Eval Determinism
open Core (Word)

theorem sameBox_returns {p : Program} (ext : Sol.TestStd.program.Extends p) (x y : Value) (s : Evm.State) :
    Returns p (SameBox.body p) SameBox.evidence [x, y] s (.bool true) s := by
  solcore_run SameBox

local instance : FormAdmission := .withFaults

-- The method's frame lifts its law to every run at an external entry.
theorem sameWord_entry (a b : Word) (s : Evm.State) :
    EntryReturns Sol.TestStd.program (SameWord.body Sol.TestStd.program) [] [.word a, .word b] s
      (.bool (decide (Evm.eq a b s ≠ Word.zero))) s :=
  Returns.atEntry Sol.TestStd.faultCatalog
    (solcore_method_frame Sol.TestStd Sol.TestStd.std.«impl#Same<word>».signature
      Sol.TestStd.std.«impl#Same<word>».same.signature Sol.TestStd.std.Same.signature
      Sol.TestStd.std.«impl#Same<word>».same.definition 0)
    rfl (by solcore_result SameWord)

#print axioms sameWord_law
#print axioms sameBox_returns
#print axioms sameWord_entry

end Solcore.Prove.Tactic.Test.Dictionary
