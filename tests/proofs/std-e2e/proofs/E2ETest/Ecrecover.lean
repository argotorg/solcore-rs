import StdProofs
import Sol.Main

/-! `tests/e2e/ecrecover`, the module `ecrecover` of `Sol.Main`, proved with std's laws: each
method's outcome is std's `ecrecover` on its fixed vector (`ecrecoverResult`, `ecrecoverState`):
the address the precompile's answer gives, or a revert with `ECRecoverCallFailed()` or
`ECRecoverFailed()`. What the precompile answers is the outside's, so which case a vector reaches
is not decided here; `s` is below the malleability bound in all three vectors, so none reverts with
`MalleableSignatureRejected()` (`ecS_bounded`). Each method has three theorems, one per case of the
answer: it answered and the word read back is not zero (the address), it answered with the zero
word (`ECRecoverFailed()`), the call failed (`ECRecoverCallFailed()`). -/
namespace Solcore.Prove.E2ETest.Ecrecover
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Main.ecrecover.EcrecoverTest.contract["recover"] as Recover
solcore_prepare Sol.Main.ecrecover.EcrecoverTest.contract["recoverFail"] as RecoverFail
solcore_prepare Sol.Main.ecrecover.EcrecoverTest.contract["recoverFailBadV"] as RecoverFailBadV

/-- The vectors' digest, `r` and `s`. -/
def ecDigest : Word := Word.ofNatModulo 0xaabbccddeeff00112233445566778899aabbccddeeff00112233445566778899
def ecR : Word := Word.ofNatModulo 0xb3ba6dd3757d18f28736e84b1296af85362b7bdf4548710733c6325abf95311d
def ecS : Word := Word.ofNatModulo 0x3523e7d34da277c59af090e44cebddb10b73be11780f028d02cf5ae5f24109fc

theorem ecS_bounded : ecS ≤ malleableBound := by decide

attribute [solcore_law] ecrecover_fits

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem recover_returns (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 27) ecR ecS s).word ≠ Word.zero)
    (nonzero : ecrecoverSigner ecDigest (Word.ofNatModulo 27) ecR ecS s ≠ Word.zero) :
    Returns p (Recover.body p) [] [] s (addressValue (ecrecoverSigner ecDigest (Word.ofNatModulo 27) ecR ecS s)) (ecrecoverAfter ecDigest (Word.ofNatModulo 27) ecR ecS s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called nonzero bound
  solcore_run Recover [bytes32_constructed, uint_constructed, fits, bound, called, nonzero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recover_zero (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 27) ecR ecS s).word ≠ Word.zero)
    (zero : ecrecoverSigner ecDigest (Word.ofNatModulo 27) ecR ecS s = Word.zero) :
    Reverts p (Recover.body p) [] [] s (errorBytes recoverFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called zero bound
  solcore_run Recover [bytes32_constructed, uint_constructed, fits, bound, called, zero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recover_callFailed (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (failed : (ecrecoverReply ecDigest (Word.ofNatModulo 27) ecR ecS s).word = Word.zero) :
    Reverts p (Recover.body p) [] [] s (errorBytes recoverCallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at failed bound
  solcore_run Recover [bytes32_constructed, uint_constructed, fits, bound, failed, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFail_returns (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 27) Word.zero ecS s).word ≠ Word.zero)
    (nonzero : ecrecoverSigner ecDigest (Word.ofNatModulo 27) Word.zero ecS s ≠ Word.zero) :
    Returns p (RecoverFail.body p) [] [] s (addressValue (ecrecoverSigner ecDigest (Word.ofNatModulo 27) Word.zero ecS s)) (ecrecoverAfter ecDigest (Word.ofNatModulo 27) Word.zero ecS s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called nonzero bound
  solcore_run RecoverFail [bytes32_constructed, uint_constructed, fits, bound, called, nonzero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFail_zero (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 27) Word.zero ecS s).word ≠ Word.zero)
    (zero : ecrecoverSigner ecDigest (Word.ofNatModulo 27) Word.zero ecS s = Word.zero) :
    Reverts p (RecoverFail.body p) [] [] s (errorBytes recoverFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called zero bound
  solcore_run RecoverFail [bytes32_constructed, uint_constructed, fits, bound, called, zero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFail_callFailed (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (failed : (ecrecoverReply ecDigest (Word.ofNatModulo 27) Word.zero ecS s).word = Word.zero) :
    Reverts p (RecoverFail.body p) [] [] s (errorBytes recoverCallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at failed bound
  solcore_run RecoverFail [bytes32_constructed, uint_constructed, fits, bound, failed, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFailBadV_returns (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 1) ecR ecS s).word ≠ Word.zero)
    (nonzero : ecrecoverSigner ecDigest (Word.ofNatModulo 1) ecR ecS s ≠ Word.zero) :
    Returns p (RecoverFailBadV.body p) [] [] s (addressValue (ecrecoverSigner ecDigest (Word.ofNatModulo 1) ecR ecS s)) (ecrecoverAfter ecDigest (Word.ofNatModulo 1) ecR ecS s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called nonzero bound
  solcore_run RecoverFailBadV [bytes32_constructed, uint_constructed, fits, bound, called, nonzero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFailBadV_zero (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (called : (ecrecoverReply ecDigest (Word.ofNatModulo 1) ecR ecS s).word ≠ Word.zero)
    (zero : ecrecoverSigner ecDigest (Word.ofNatModulo 1) ecR ecS s = Word.zero) :
    Reverts p (RecoverFailBadV.body p) [] [] s (errorBytes recoverFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at called zero bound
  solcore_run RecoverFailBadV [bytes32_constructed, uint_constructed, fits, bound, called, zero, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

theorem recoverFailBadV_callFailed (s : Evm.State) (fits : (freePtr s).val + 128 ≤ wordModulus)
    (failed : (ecrecoverReply ecDigest (Word.ofNatModulo 1) ecR ecS s).word = Word.zero) :
    Reverts p (RecoverFailBadV.body p) [] [] s (errorBytes recoverCallFailed) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bound := ecS_bounded
  simp only [ecDigest, ecR, ecS] at failed bound
  solcore_run RecoverFailBadV [bytes32_constructed, uint_constructed, fits, bound, failed, ecrecoverResult,
    ecrecoverState, ecDigest, ecR, ecS]

end
end Solcore.Prove.E2ETest.Ecrecover
