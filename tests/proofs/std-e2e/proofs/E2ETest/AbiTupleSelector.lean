import StdProofs
import Sol.Main

/-! `tests/e2e/abi-tuple-selector`, the module `abi_tuple_selector` of `Sol.Main` (its contract
`Pair`): `f`, which returns 7 for any tuple, and `echo`, which returns its tuple. `tupleSelector` is
not in the SAIL document (its type is not known to the writer) and `trap` reads the calldata's
selector through `selector_matches`, whose law is the entry command's. -/
namespace Solcore.Prove.E2ETest.AbiTupleSelector
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.abi_tuple_selector.Pair.contract["f"] as SelF
solcore_prepare Sol.Main.abi_tuple_selector.Pair.contract["echo"] as SelEcho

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

end
end Solcore.Prove.E2ETest.AbiTupleSelector
