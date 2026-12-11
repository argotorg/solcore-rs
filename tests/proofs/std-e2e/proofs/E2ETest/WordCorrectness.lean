import StdProofs
import Sol.Main

/-! `tests/e2e/std-word-correctness`, the module `std_word_correctness` of `Sol.Main`, proved with
std's laws: `minOf` and `maxOf` return the smaller and the larger word through `minWord` and
`maxWord`. `recoverInvalidAfterDirtyScratch` is not here (`ecrecover`'s outside call; not tried in
this round). -/

namespace Solcore.Prove.E2ETest.WordCorrectness
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.std_word_correctness.StdWordCorrectness.contract["minOf"] as MinOf
solcore_prepare Sol.Main.std_word_correctness.StdWordCorrectness.contract["maxOf"] as MaxOf

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem minOf_returns (a b : Word) (s : Evm.State) :
    Returns p (MinOf.body p) [] [uintValue a, uintValue b] s (uintValue (if a > b then b else a)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run MinOf [uint_constructed]

theorem maxOf_returns (a b : Word) (s : Evm.State) :
    Returns p (MaxOf.body p) [] [uintValue a, uintValue b] s (uintValue (if a > b then a else b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run MaxOf [uint_constructed]
end
end Solcore.Prove.E2ETest.WordCorrectness
