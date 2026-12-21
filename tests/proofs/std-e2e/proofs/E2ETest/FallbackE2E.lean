import StdProofs
import Sol.Main

/-! `tests/e2e/fallback`, the module `fallback_e2e` of `Sol.Main` (`fallback` is a keyword, so the
copy's module name has a suffix), proved with std's laws: `answer` returns 42 and the fallback's
body reverts with the bytes of "fallback-was-called" (`revertLit`). Which calldata reaches the
fallback, and the refusal of a payment, are the dispatcher's. -/
namespace Solcore.Prove.E2ETest.FallbackE2E
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.fallback_e2e.WithFallback.contract["answer"] as Answer
solcore_prepare Sol.Main.fallback_e2e.WithFallback.contract["fallback"] as Fallback

/-- The bytes of "fallback-was-called". -/
def calledMessage : Evm.Bytes := [102, 97, 108, 108, 98, 97, 99, 107, 45, 119, 97, 115, 45, 99, 97, 108, 108, 101, 100]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem answer_returns (s : Evm.State) :
    Returns p (Answer.body p) [] [] s (uintValue (Word.ofNatModulo 42)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Answer [uint_constructed]

theorem fallback_reverts (s : Evm.State) :
    Reverts p (Fallback.body p) [] [] s calledMessage := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Fallback [calledMessage]

end
end Solcore.Prove.E2ETest.FallbackE2E
