import StdProofs
import Sol.Main

/-! `tests/e2e/revert`, the module `revert` of `Sol.Main`, proved with std's laws: `fail` stores
`0xdeadbeef` at 0 and reverts with memory's bytes 28 to 32, `de ad be ef`, for every argument. -/
namespace Solcore.Prove.E2ETest.Revert
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.revert.RevertExpectation.contract["fail"] as Fail

/-- The four bytes at 28 after `mstore(0, 0xdeadbeef)`, whatever memory held. -/
theorem deadbeef_bytes (m : Nat → Evm.Byte) :
    Evm.readBytes (Evm.writeWord m 0 (Word.ofNatModulo 0xdeadbeef)) 28 4 = [0xde, 0xad, 0xbe, 0xef] := by
  simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, List.range_succ]
  decide +kernel

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem fail_reverts (x : Word) (s : Evm.State) :
    Reverts p (Fail.body p) [] [uintValue x] s [0xde, 0xad, 0xbe, 0xef] := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have bytes := deadbeef_bytes h.evm.memory
  have w0 : (Word.zero : Word).val + 32 ≤ Core.wordModulus := by decide
  have w4 : ¬ (Word.ofNatModulo 4 : Word).val = 0 := by decide
  have w28 : (Word.ofNatModulo 28 : Word).val + (Word.ofNatModulo 4 : Word).val ≤ Core.wordModulus := by decide
  have v28 : (Word.ofNatModulo 28 : Word).val = 28 := rfl
  have v4 : (Word.ofNatModulo 4 : Word).val = 4 := rfl
  have v0 : (Word.zero : Word).val = 0 := rfl
  have w32 : 32 ≤ Core.wordModulus := by decide
  solcore_opcode Fail fuel 0 [w32, Evm.mstore, Evm.revert, Evm.withMemory, w0, w4, w28, v28, v4, v0, bytes]

end
end Solcore.Prove.E2ETest.Revert
