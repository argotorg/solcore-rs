import StdProofs
import Sol.Main

/-! `tests/e2e/evm-word-boundaries`, the module `evm_word_boundaries` of `Sol.Main`, proved with std's
laws: each method returns, as a `uint256`, its inline assembly opcode on its arguments' words
(`div`, `sdiv`, `smod`, `addmod`, `mulmod`, `shl`, `shr`, `sar`, `byte`, `clz`, `signextend`), for
every argument; the test vectors in the contract are instances. -/
namespace Solcore.Prove.E2ETest.EvmWordBoundaries
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["unsignedDivide"] as UnsignedDivide
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["signedDivide"] as SignedDivide
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["signedRemainder"] as SignedRemainder
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["addModulo"] as AddModulo
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["multiplyModulo"] as MultiplyModulo
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["shiftLeft"] as ShiftLeft
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["shiftRight"] as ShiftRight
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["shiftArithmetic"] as ShiftArithmetic
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["extractByte"] as ExtractByte
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["leadingZeros"] as LeadingZeros
solcore_prepare Sol.Main.evm_word_boundaries.EvmWordBoundaries.contract["signExtend"] as SignExtend

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem unsignedDivide_returns (a b : Word) (s : Evm.State) :
    Returns p (UnsignedDivide.body p) [] [uintValue a, uintValue b] s (uintValue (a.udiv b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode UnsignedDivide fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem signedDivide_returns (a b : Word) (s : Evm.State) :
    Returns p (SignedDivide.body p) [] [uintValue a, uintValue b] s (uintValue (Word.sdiv a b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode SignedDivide fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem signedRemainder_returns (a b : Word) (s : Evm.State) :
    Returns p (SignedRemainder.body p) [] [uintValue a, uintValue b] s (uintValue (Word.smod a b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode SignedRemainder fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem addModulo_returns (a b c : Word) (s : Evm.State) :
    Returns p (AddModulo.body p) [] [uintValue a, uintValue b, uintValue c] s (uintValue (Word.addMod a b c)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode AddModulo fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem multiplyModulo_returns (a b c : Word) (s : Evm.State) :
    Returns p (MultiplyModulo.body p) [] [uintValue a, uintValue b, uintValue c] s (uintValue (Word.mulMod a b c)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode MultiplyModulo fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem shiftLeft_returns (a b : Word) (s : Evm.State) :
    Returns p (ShiftLeft.body p) [] [uintValue a, uintValue b] s (uintValue (b.shiftLeft a)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode ShiftLeft fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem shiftRight_returns (a b : Word) (s : Evm.State) :
    Returns p (ShiftRight.body p) [] [uintValue a, uintValue b] s (uintValue (b.shiftRight a)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode ShiftRight fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem shiftArithmetic_returns (a b : Word) (s : Evm.State) :
    Returns p (ShiftArithmetic.body p) [] [uintValue a, uintValue b] s (uintValue (b.shiftArithmeticRight a)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode ShiftArithmetic fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem extractByte_returns (a b : Word) (s : Evm.State) :
    Returns p (ExtractByte.body p) [] [uintValue a, uintValue b] s (uintValue (Word.byteAt a b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode ExtractByte fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem leadingZeros_returns (a : Word) (s : Evm.State) :
    Returns p (LeadingZeros.body p) [] [uintValue a] s (uintValue (Word.clz a)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode LeadingZeros fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

theorem signExtend_returns (a b : Word) (s : Evm.State) :
    Returns p (SignExtend.body p) [] [uintValue a, uintValue b] s (uintValue (Word.signExtend a b)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_opcode SignExtend fuel 0 [Evm.div, Evm.sdiv, Evm.smod, Evm.addmod, Evm.mulmod, Evm.shl, Evm.shr, Evm.sar, Evm.byte, Evm.clz, Evm.signextend, uint_constructed]

end
end Solcore.Prove.E2ETest.EvmWordBoundaries
