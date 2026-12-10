import Solcore.Prove.Tactic.Test.Fixture

/-! Running pure bodies over the fixture: a match on a bool, on a word literal with a default and
on a pair, an impl method, and a generic function at a type with its dictionary. -/
namespace Solcore.Prove.Tactic.Test.Pure
open Fixture SourceSemantics Dynamic Eval
open Core (Word)

-- Projecting a registered law at the closed program, where the extension is the identity.
example (b : Bool) (s : Evm.State) :
    Returns Sol.TestStd.program (Flip.body Sol.TestStd.program) [] [.bool b] s (.bool (!b)) s := by
  solcore_result Flip

solcore_prepare Sol.TestMain.main.isSame.definition as IsSame

-- At the default recursion depth: the preparation's depth does not grow with a body's nodes.
solcore_prepare Sol.TestMain.main.steps.definition as Steps

-- A body of the library on top runs through the base library's laws along the extension chain.
theorem isSame_returns {q : Program} (ext : Sol.TestMain.program.Extends q) (a b : Word) (s : Evm.State) :
    Returns q (IsSame.body q) [] [.word a, .word b] s (.bool (!decide (Evm.eq a b s ≠ Word.zero))) s := by
  solcore_run IsSame

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem flip_returns (b : Bool) (s : Evm.State) :
    Returns p (Flip.body p) [] [.bool b] s (.bool (!b)) s := by solcore_result Flip

theorem nonzero_returns (w : Word) (s : Evm.State) :
    Returns p (Nonzero.body p) [] [.word w] s (.bool (decide (w ≠ Word.zero))) s := by solcore_result Nonzero

theorem both_returns (a b : Bool) (s : Evm.State) :
    Returns p (Both.body p) [] [.bool a, .bool b] s (.bool (a && b)) s := by solcore_result Both

theorem sameWord_returns (a b : Word) (s : Evm.State) :
    Returns p (SameWord.body p) [] [.word a, .word b] s (.bool (decide (Evm.eq a b s ≠ Word.zero))) s := by
  solcore_result SameWord

theorem differ_returns (a b : Word) (s : Evm.State) :
    Returns p (Differ.body p) Differ.evidence [.word a, .word b] s (.bool (!decide (Evm.eq a b s ≠ Word.zero))) s := by
  solcore_result Differ

#print axioms flip_returns
#print axioms nonzero_returns
#print axioms both_returns
#print axioms sameWord_returns
#print axioms differ_returns
#print axioms isSame_returns

end Solcore.Prove.Tactic.Test.Pure
