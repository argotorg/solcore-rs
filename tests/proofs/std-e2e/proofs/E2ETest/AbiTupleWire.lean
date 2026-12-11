import StdProofs
import Sol.Main

/-! `tests/e2e/abi-tuple-wire`, the module `abi_tuple_wire` of `Sol.Main` (its contract `Wire`):
the methods that add the words of their arguments, tuples matched, with `strlen` of a
`memory<string>` component (returns, and `f`'s checked addition's revert), and `staticResult`.
`twoResults` and `oneResult` build a `memory<string>` from a literal, and `arr` and `arrayNested`
index a calldata array, which have no laws yet. `Wire`'s dispatcher is loaded, but the entry
command has no spelling of a `memory<string>` argument (`SigString<memory(string)>`), so there is no
entry theorem. -/
namespace Solcore.Prove.E2ETest.AbiTupleWire
open StdLaws SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["f"] as F
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["g"] as G
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["flat"] as Flat
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["aliasArg"] as AliasArg
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["mid"] as Mid
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["nested"] as Nested
solcore_prepare Sol.Main.abi_tuple_wire.Wire.contract["staticResult"] as StaticResult

/-- The length word of the string at `b`. -/
abbrev lenAt (s : Evm.State) (b : Word) : Word := Evm.readWord s.memory b.val

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem f_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (F.body p) [] [.product (uintValue x) (uintValue y)] s (uintValue (x.add y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run F [StdLaws.checkedResult, checkedState, ok]

theorem f_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (F.body p) [] [.product (uintValue x) (uintValue y)] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run F [StdLaws.checkedResult, checkedState, over]

theorem g_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (G.body p) [] [.product (uintValue a) (RepMemoryString.encode b)] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run G [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem aliasArg_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (AliasArg.body p) [] [.product (uintValue a) (RepMemoryString.encode b)] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run AliasArg [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem flat_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok : AddFits a (lenAt s b)) :
    Returns p (Flat.body p) [] [uintValue a, RepMemoryString.encode b] s
      (uintValue (a.add (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Flat [StdLaws.checkedResult, checkedState, uint_constructed, room, ok]

theorem mid_returns (a n b z : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits a n) (ok2 : AddFits (a.add n) (lenAt s b)) (ok3 : AddFits ((a.add n).add (lenAt s b)) z) :
    Returns p (Mid.body p) [] [uintValue a, .product (uintValue n) (RepMemoryString.encode b), uintValue z] s
      (uintValue (((a.add n).add (lenAt s b)).add z)) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Mid [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2, ok3]

theorem nested_returns (n b z : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus)
    (ok1 : AddFits n (lenAt s b)) (ok2 : AddFits (n.add (lenAt s b)) z) :
    Returns p (Nested.body p) [] [.product (.product (uintValue n) (RepMemoryString.encode b)) (uintValue z)] s
      (uintValue ((n.add (lenAt s b)).add z)) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Nested [StdLaws.checkedResult, checkedState, uint_constructed, room, ok1, ok2]

theorem staticResult_returns (s : Evm.State) :
    Returns p (StaticResult.body p) [] [] s
      (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 9))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run StaticResult [uint_constructed]

end
end Solcore.Prove.E2ETest.AbiTupleWire
