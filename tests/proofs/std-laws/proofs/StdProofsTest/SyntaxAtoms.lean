import StdProofs

/-! A project importing std's proofs, with `StdLaws` open, can bind the words std's commands
use after their names (`named`, `checking`, `giving`, `returning`, `via`) and a one-letter name:
those atoms are non-reserved. `scripts/check-syntax-atoms.py` keeps new ones so. -/
namespace Solcore.Prove.StdProofsTest.SyntaxAtoms
open Solcore.Prove StdLaws

def bound (named checking giving returning via t : Nat) : Nat :=
  named + checking + giving + returning + via + t

example : bound 1 1 1 1 1 1 = 6 := rfl

end Solcore.Prove.StdProofsTest.SyntaxAtoms
