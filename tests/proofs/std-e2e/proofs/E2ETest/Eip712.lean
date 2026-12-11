import StdProofs
import Sol.Main

/-! `tests/e2e/eip712`, the module `eip712` of `Sol.Main`, proved with std's laws:
`domainSeparator` returns std's `domainSeparator` of the hashes of "Ether Mail" and "1", chain 1
and the spec's verifying contract, from a free pointer with 160 bytes above it, and that word is
the one the e2e test expects. `structHash`, `digest` and `verify` call std's `concat` at `bytes32`
arguments, which has no law, and are not proved here. -/
namespace Solcore.Prove.E2ETest.Eip712
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.eip712.EIP712Mail.contract["domainSeparator"] as DomainSeparator
solcore_prepare Sol.Main.eip712.mailDomainSeparator.definition as MailDomainSeparator

/-- `keccakLit("Ether Mail")`, `keccakLit("1")` and the verifying contract. -/
def mailName : Word := Evm.hashBytes [69, 116, 104, 101, 114, 32, 77, 97, 105, 108]
def mailVersion : Word := Evm.hashBytes [49]
def mailContract : Word := Word.ofNatModulo 0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC

/-- The domain separator is the word the e2e test expects. -/
theorem mailSeparator_value :
    domainSeparator mailName mailVersion (Word.ofNatModulo 1) mailContract =
      Word.ofNatModulo 0xf2cee375fa42b42143804025fc449deafd50cc031ca257e0b194a650a912090f := by
  decide +kernel

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

attribute [local solcore_law] eip712DomainSeparator_fits in
/-- `mailDomainSeparator()` hashes the five words at the free pointer. -/
theorem mailDomainSeparator_law (h : Heap) (fits : (freePtr h.evm).val + 160 ≤ wordModulus) :
    CallOutcome (applyFunction p MailDomainSeparator.instantiation [] []) h
      (.ok (bytes32Value (domainSeparator mailName mailVersion (Word.ofNatModulo 1) mailContract)))
      (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract h.evm) := by
  have clean : AddressClean (Word.ofNatModulo 0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC) := by decide
  solcore_run MailDomainSeparator [fits, bytes32_constructed, uint_constructed, guardedResult, guardedState,
    AddressClean, clean, mailName, mailVersion, mailContract]

theorem domainSeparator_returns (s : Evm.State) (fits : (freePtr s).val + 160 ≤ wordModulus) :
    Returns p (DomainSeparator.body p) [] [] s
      (bytes32Value (domainSeparator mailName mailVersion (Word.ofNatModulo 1) mailContract))
      (domainState mailName mailVersion (Word.ofNatModulo 1) mailContract s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have law := mailDomainSeparator_law ext
  solcore_run DomainSeparator [fits]

end
end Solcore.Prove.E2ETest.Eip712
