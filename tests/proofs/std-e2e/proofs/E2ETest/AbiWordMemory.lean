import StdProofs
import Sol.Main

/-! `tests/e2e/abi-word-memory`, the module `abi_word_memory` of `Sol.Main` (its contract
`AbiWordMemory`): `calldataScalar` decodes a raw `word` at calldata offset 4 with
`CalldataWordReader` (std's `WordDecode.law`, restated at the method's own prepared callee) and
returns it when it equals the argument. The other seven methods stop: `scalar`,
`truncatedScalar` and the arrays need `abi_decode` with `MemoryWordReader` and `memory<DynArray>`'s
encoder and decoder, which have no laws; `truncatedCalldata` needs a truncation law of
`WordDecode`, which std's proofs do not state. -/
namespace Solcore.Prove.E2ETest.AbiWordMemory
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.abi_word_memory.AbiWordMemory.contract["calldataScalar"] as CalldataScalar

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem calldataScalar_returns (v : Word) (s : Evm.State)
    (bound : 36 ≤ (Evm.calldatasize s).val) (word : wordAt s 4 = v) :
    Returns p (CalldataScalar.body p) [] [uintValue v] s (uintValue v) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have at4 : (Word.ofNatModulo 4).val + Word.zero.val = 4 := rfl
  have dec (cells : List Cell) : CallOutcome (invokeBody p (CalldataScalar.method5 p) WordDecode.evidence
      [decoderValue (.constructor (.builtin .word)) (Word.ofNatModulo 4), .word Word.zero]) ⟨cells, h.evm⟩
      (.ok (.word v)) h.evm := by
    have law := @WordDecode.law p (by solcore_extension) (Word.ofNatModulo 4) Word.zero ⟨cells, h.evm⟩
      (by rw [at4]; omega)
    rw [at4, word] at law
    exact law
  solcore_run CalldataScalar [reader_constructed, decoder_constructed, uint_constructed]

end
end Solcore.Prove.E2ETest.AbiWordMemory
