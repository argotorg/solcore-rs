import StdProofs
import Sol.Main

/-! `tests/e2e/p256verify`, the module `p256verify` of `Sol.Main`, proved with std's laws: each
method calls `p256verify` on its fixed vector, so its outcome is std's `p256Result` in the state
`p256State` (`p256verify_fits`), in all three cases: `true` when the precompile at 0x100 answers
and leaves the word one, `false` when it leaves another word, a revert with
`P256VerifyCallFailed()` when the call fails. What the precompile answers is the outside's, so
which case holds for the vectors (the test expects `true`, then `false`) is not a fact here. -/
namespace Solcore.Prove.E2ETest.P256verify
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Main.p256verify.P256Test.contract["verifyValid"] as VerifyValid
solcore_prepare Sol.Main.p256verify.P256Test.contract["verifyInvalid"] as VerifyInvalid

/-- The two digests, and the signature and key both methods pass (abbreviations, so that a rewrite
stated with them applies to the literals the run produces). -/
abbrev p256Digest : Word := Word.ofNatModulo 0xabcdef00112233445566778899aabbccddeeff00112233445566778899aabbcc
abbrev p256Tampered : Word := Word.ofNatModulo 0xabcdef00112233445566778899aabbccddeeff00112233445566778899aabbcd
abbrev p256R : Word := Word.ofNatModulo 0xa29295460e251beea1bdc9b84b2f3fe8e3a3e4d872baa3c55b78c9e448190ea9
abbrev p256S : Word := Word.ofNatModulo 0x2d854575b092b3732d3d73c8414bda17f907776894cff2e8e25e733d200f3f5c
abbrev p256Qx : Word := Word.ofNatModulo 0x6079df2480f92e4cf526c08e32ab82aed6599fddb777a039612fe7c9ef0247ba
abbrev p256Qy : Word := Word.ofNatModulo 0xe2b4793e7c77585508c4780e4e53a36deefbb3548f4380ee6df04863cfc54c2d

attribute [solcore_law] p256verify_fits

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `verifyValid` gives `p256verify`'s outcome on the valid vector. -/
theorem verifyValid_outcome (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p VerifyValid.instantiation [] []) h
      (p256Result p256Digest p256R p256S p256Qx p256Qy h.evm) (p256State p256Digest p256R p256S p256Qx p256Qy h.evm) := by
  generalize result : p256Result p256Digest p256R p256S p256Qx p256Qy h.evm = r
  cases r <;> solcore_run VerifyValid [bytes32_constructed, fits, result]

/-- `verifyInvalid` gives `p256verify`'s outcome on the tampered digest. -/
theorem verifyInvalid_outcome (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p VerifyInvalid.instantiation [] []) h
      (p256Result p256Tampered p256R p256S p256Qx p256Qy h.evm)
      (p256State p256Tampered p256R p256S p256Qx p256Qy h.evm) := by
  generalize result : p256Result p256Tampered p256R p256S p256Qx p256Qy h.evm = r
  cases r <;> solcore_run VerifyInvalid [bytes32_constructed, fits, result]

end
end Solcore.Prove.E2ETest.P256verify
