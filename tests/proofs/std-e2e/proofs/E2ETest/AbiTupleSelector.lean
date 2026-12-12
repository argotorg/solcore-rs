import StdProofs
import Sol.Main

/-! `tests/e2e/abi-tuple-selector`, the module `abi_tuple_selector` of `Sol.Main` (its contract
`Pair`): `f`, which returns 7 for any tuple, `echo`, which returns its tuple, and `tupleSelector`,
which returns the selector of `Descriptor`, `f((uint256,uint256))`: `0xd4362978`, as the e2e test
expects. The selector's law is `solcore_selector`'s, over the packages that spell the module's `F`
(`SigString<F>`, "f") and the `TupleValue` of two `uint256` (`(uint256,uint256)`); the word is
checked by the kernel. `trap` reads the calldata's selector through `selector_matches`, whose law is
the entry command's. -/
namespace Solcore.Prove.E2ETest.AbiTupleSelector
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (nominalWord)

local notation "nonPayable" => TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id []

solcore_prepare Sol.Main.abi_tuple_selector.Pair.contract["f"] as SelF
solcore_prepare Sol.Main.abi_tuple_selector.Pair.contract["echo"] as SelEcho
solcore_prepare Sol.Main.abi_tuple_selector.Pair.contract["tupleSelector"] as SelTuple

-- `Descriptor = Method<F, NonPayable, Wrapped, uint256, function (Wrapped) returns (uint256)>`.
solcore_sig_leaf Sol.Main.abi_tuple_selector.«impl#SigString<F>» as SigF in Sol.Main.program := "f"
solcore_fields_pair FieldsUint FieldsUint as FieldsUintUint
solcore_fields_tuple FieldsUintUint as FieldsTupleUintUint
solcore_selector SigF FieldsTupleUintUint as DescriptorSelector in Sol.Main.program
  at [nonPayable, uintTy, .function (FieldsTupleUintUint.member).goal.subject uintTy]

example : SigF.bytes ++ [40] ++ FieldsTupleUintUint.bytes ++ [41] =
    "f((uint256,uint256))".toUTF8.data.toList := by decide +kernel

theorem descriptor_word :
    methodSelector SigF.bytes FieldsTupleUintUint.bytes = Word.ofNatModulo 0xd4362978 := by
  decide +kernel

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem f_returns (v : Value) (s : Evm.State) :
    Returns p (SelF.body p) [] [v] s (uintValue (Word.ofNatModulo 7)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SelF [uint_constructed]

theorem echo_returns (v : Value) (s : Evm.State) : Returns p (SelEcho.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SelEcho

/-- `Selector.compute(@Descriptor)`: the bytes4 `0xd4362978`. -/
theorem tupleSelector_returns (s : Evm.State) :
    Returns p (SelTuple.body p) [] [] s (nominalWord Sol.Std.std.bytes4.id (Word.ofNatModulo 0xd4362978)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SelTuple [descriptor_word]

end
end Solcore.Prove.E2ETest.AbiTupleSelector
