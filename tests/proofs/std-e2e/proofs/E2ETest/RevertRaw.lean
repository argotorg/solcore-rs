import StdProofs
import Sol.Main

/-! `tests/e2e/revert-raw`, the module `revert_raw` of `Sol.Main`, proved with std's laws: `answer`
returns 42 and `noAnswer` reverts with the bytes of "regression" (`my_revert`'s `revertLit`). -/
namespace Solcore.Prove.E2ETest.RevertRaw
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.revert_raw.Foo.contract["noAnswer"] as NoAnswer
solcore_prepare Sol.Main.revert_raw.Foo.contract["answer"] as Answer
solcore_prepare Sol.Main.revert_raw.my_revert.definition as MyRevert

/-- The bytes of "regression". -/
def regression : Evm.Bytes := [114, 101, 103, 114, 101, 115, 115, 105, 111, 110]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem answer_returns (s : Evm.State) :
    Returns p (Answer.body p) [] [] s (uintValue (Word.ofNatModulo 42)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Answer [uint_constructed]

/-- `my_revert()` reverts with the bytes of "regression". -/
theorem myRevert_law (h : Heap) :
    CallOutcome (applyFunction p MyRevert.instantiation [] []) h
      (.error (.fault (.halted (.revert regression)))) (revertScratch regression h.evm) := by
  solcore_run MyRevert [regression]

theorem noAnswer_reverts (s : Evm.State) :
    Reverts p (NoAnswer.body p) [] [] s regression := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have law := myRevert_law ext
  solcore_run NoAnswer [regression]

end
end Solcore.Prove.E2ETest.RevertRaw
