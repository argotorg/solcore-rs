import StdProofs
import Sol.Main

/-! `tests/e2e/p256verify`, the module `p256verify` of `Sol.Main`, proved with std's laws: each
method calls `p256verify` on its fixed vector, so its outcome is std's: `true` when the precompile
at 0x100 answers and leaves the word one, a revert with `P256VerifyCallFailed()` when the call
fails. What the precompile answers is the outside's, so the vectors' expected `true` and `false`
are premises here, not facts. The case of an answer that leaves another word (`false`, the
`verifyInvalid` vector's expectation) has no std law yet (`StdProofs/Eip7951.lean`). -/
namespace Solcore.Prove.E2ETest.P256verify
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Main.p256verify.P256Test.contract["verifyValid"] as VerifyValid
solcore_prepare Sol.Main.p256verify.P256Test.contract["verifyInvalid"] as VerifyInvalid

/-- The two digests, and the signature and key both methods pass. -/
def p256Digest : Word := Word.ofNatModulo 0xabcdef00112233445566778899aabbccddeeff00112233445566778899aabbcc
def p256Tampered : Word := Word.ofNatModulo 0xabcdef00112233445566778899aabbccddeeff00112233445566778899aabbcd
def p256R : Word := Word.ofNatModulo 0xa29295460e251beea1bdc9b84b2f3fe8e3a3e4d872baa3c55b78c9e448190ea9
def p256S : Word := Word.ofNatModulo 0x2d854575b092b3732d3d73c8414bda17f907776894cff2e8e25e733d200f3f5c
def p256Qx : Word := Word.ofNatModulo 0x6079df2480f92e4cf526c08e32ab82aed6599fddb777a039612fe7c9ef0247ba
def p256Qy : Word := Word.ofNatModulo 0xe2b4793e7c77585508c4780e4e53a36deefbb3548f4380ee6df04863cfc54c2d

attribute [solcore_law] p256verify_one p256verify_failed

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `verifyValid` returns `true` when the precompile answers and leaves the word one. -/
theorem verifyValid_true (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (called : (p256Reply p256Digest p256R p256S p256Qx p256Qy h.evm).word ≠ Word.zero)
    (one : p256Word p256Digest p256R p256S p256Qx p256Qy h.evm = Word.ofNatModulo 1) :
    CallOutcome (applyFunction p VerifyValid.instantiation [] []) h (.ok (.bool true)) (p256After p256Digest p256R p256S p256Qx p256Qy h.evm) := by
  simp only [p256Digest, p256R, p256S, p256Qx, p256Qy] at called one
  solcore_run VerifyValid [bytes32_constructed, called, one, fits, p256Result, p256State, p256Digest, p256R, p256S, p256Qx, p256Qy]

/-- `verifyValid` reverts with `P256VerifyCallFailed()` when the call fails. -/
theorem verifyValid_failed (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (failed : (p256Reply p256Digest p256R p256S p256Qx p256Qy h.evm).word = Word.zero) :
    CallOutcome (applyFunction p VerifyValid.instantiation [] []) h
      (.error (.fault (.halted (.revert (errorBytes p256CallFailed)))))
      (errorState p256CallFailed (p256Called p256Digest p256R p256S p256Qx p256Qy h.evm)) := by
  simp only [p256Digest, p256R, p256S, p256Qx, p256Qy] at failed
  solcore_run VerifyValid [bytes32_constructed, failed, fits, p256Result, p256State, p256Digest, p256R, p256S, p256Qx, p256Qy]

/-- `verifyInvalid` returns `true` when the precompile answers and leaves the word one. -/
theorem verifyInvalid_true (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (called : (p256Reply p256Tampered p256R p256S p256Qx p256Qy h.evm).word ≠ Word.zero)
    (one : p256Word p256Tampered p256R p256S p256Qx p256Qy h.evm = Word.ofNatModulo 1) :
    CallOutcome (applyFunction p VerifyInvalid.instantiation [] []) h (.ok (.bool true)) (p256After p256Tampered p256R p256S p256Qx p256Qy h.evm) := by
  simp only [p256Tampered, p256R, p256S, p256Qx, p256Qy] at called one
  solcore_run VerifyInvalid [bytes32_constructed, called, one, fits, p256Result, p256State, p256Tampered, p256R, p256S, p256Qx, p256Qy]

/-- `verifyInvalid` reverts with `P256VerifyCallFailed()` when the call fails. -/
theorem verifyInvalid_failed (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus)
    (failed : (p256Reply p256Tampered p256R p256S p256Qx p256Qy h.evm).word = Word.zero) :
    CallOutcome (applyFunction p VerifyInvalid.instantiation [] []) h
      (.error (.fault (.halted (.revert (errorBytes p256CallFailed)))))
      (errorState p256CallFailed (p256Called p256Tampered p256R p256S p256Qx p256Qy h.evm)) := by
  simp only [p256Tampered, p256R, p256S, p256Qx, p256Qy] at failed
  solcore_run VerifyInvalid [bytes32_constructed, failed, fits, p256Result, p256State, p256Tampered, p256R, p256S, p256Qx, p256Qy]

end
end Solcore.Prove.E2ETest.P256verify
