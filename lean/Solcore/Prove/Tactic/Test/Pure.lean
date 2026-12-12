import Solcore.Prove.Tactic.Test.Fixture

/-! Running pure bodies over the fixture: a match on a bool, on a word literal with a default and
on a pair, an impl method, and a generic function at a type with its dictionary. -/
namespace Solcore.Prove.Tactic.Test.Pure
open Fixture SourceSemantics Dynamic Eval
open Core (Word)

section
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem flip_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p Flip.instantiation [] [.bool b]) h (.ok (.bool (!b))) h.evm := by
  cases b <;> solcore_run Flip

@[solcore_law] theorem both_law (a b : Bool) (h : Heap) :
    CallOutcome (applyFunction p Both.instantiation [] [.bool a, .bool b]) h (.ok (.bool (a && b))) h.evm := by
  cases a <;> cases b <;> solcore_run Both

@[solcore_law] theorem differ_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Differ.instantiation Differ.evidence [.word a, .word b]) h
      (.ok (.bool (!decide (Evm.eq a b h.evm ≠ Word.zero)))) h.evm := by
  solcore_run Differ

end

-- Projecting a registered law at the closed program, where the extension is the identity.
example (b : Bool) (s : Evm.State) :
    Returns Sol.TestStd.program (Flip.body Sol.TestStd.program) [] [.bool b] s (.bool (!b)) s := by
  solcore_project Flip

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
    Returns p (Flip.body p) [] [.bool b] s (.bool (!b)) s := by solcore_project Flip

theorem nonzero_returns (w : Word) (s : Evm.State) :
    Returns p (Nonzero.body p) [] [.word w] s (.bool (decide (w ≠ Word.zero))) s := by solcore_project Nonzero

theorem both_returns (a b : Bool) (s : Evm.State) :
    Returns p (Both.body p) [] [.bool a, .bool b] s (.bool (a && b)) s := by solcore_project Both

theorem sameWord_returns (a b : Word) (s : Evm.State) :
    Returns p (SameWord.body p) [] [.word a, .word b] s (.bool (decide (Evm.eq a b s ≠ Word.zero))) s := by
  solcore_project SameWord

theorem differ_returns (a b : Word) (s : Evm.State) :
    Returns p (Differ.body p) Differ.evidence [.word a, .word b] s (.bool (!decide (Evm.eq a b s ≠ Word.zero))) s := by
  solcore_project Differ

#solcore_check_axioms flip_returns nonzero_returns both_law both_returns sameWord_returns
  differ_returns isSame_returns

end Solcore.Prove.Tactic.Test.Pure
