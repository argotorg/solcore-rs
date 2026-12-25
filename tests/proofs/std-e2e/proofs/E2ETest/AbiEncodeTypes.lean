import StdProofs
import Sol.Main

/-! `tests/e2e/abi-encode-types`, the module `abi_encode_types` of `Sol.Main` (its contract
`AbiEncodeTypes`): `abi_encode` of a `uint256`, a `bool` and an `address`, each a `memory<bytes>`
at the old free pointer. `wordEncoded` writes the word, then the length, then the new free pointer.
`encPair` (`abi_encode` of a pair), `encStr` (a `memory<string>` from a literal) and `encArr` (a
`DynArray` literal and its encoder) are not proved here. -/
namespace Solcore.Prove.E2ETest.AbiEncodeTypes
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.abi_encode_types.AbiEncodeTypes.contract["encUint"] as EncUint
solcore_prepare Sol.Main.abi_encode_types.AbiEncodeTypes.contract["encBool"] as EncBool
solcore_prepare Sol.Main.abi_encode_types.AbiEncodeTypes.contract["encAddr"] as EncAddr

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem encUint_returns (w : Word) (s : Evm.State) (fits : (freePtr s).val + 64 ≤ wordModulus) :
    Returns p (EncUint.body p) [] [uintValue w] s (RepMemoryBytes.encode (freePtr s)) (wordEncoded s w) := by
  apply returns_of_outcome
  intro h start
  subst s
  have enc (cells : List Cell) := abiEncodeUint_law (p := p) (by solcore_extension) w ⟨cells, h.evm⟩ fits
  solcore_run EncUint [RepMemoryBytes.encode]

theorem encBool_returns (b : Bool) (s : Evm.State) (fits : (freePtr s).val + 64 ≤ wordModulus) :
    Returns p (EncBool.body p) [] [.bool b] s (RepMemoryBytes.encode (freePtr s)) (wordEncoded s (flagWord b)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have enc (cells : List Cell) := abiEncodeBool_law (p := p) (by solcore_extension) b ⟨cells, h.evm⟩ fits
  solcore_run EncBool [RepMemoryBytes.encode]

theorem encAddr_returns (w : Word) (s : Evm.State) (fits : (freePtr s).val + 64 ≤ wordModulus) :
    Returns p (EncAddr.body p) [] [addressValue w] s (RepMemoryBytes.encode (freePtr s)) (wordEncoded s w) := by
  apply returns_of_outcome
  intro h start
  subst s
  have enc (cells : List Cell) := abiEncodeAddress_law (p := p) (by solcore_extension) w ⟨cells, h.evm⟩ fits
  solcore_run EncAddr [RepMemoryBytes.encode]

end
end Solcore.Prove.E2ETest.AbiEncodeTypes
