import StdProofs
import Sol.Main

/-! `tests/e2e/basic`, the module `basic` of `Sol.Main` (its contract `C`), proved with std's laws:
the checked arithmetic, the bit operations and the compound assignments over `uint256` (returns
and reverts), the identity methods and the constant ones. `callSelf` and `callSelfInvalid`
(`to_bytes`, `truncate`, `raw_call`), `addmod3` (`addmod`) and `mulmod3` (`mulmod`) are not here:
those std bodies have no laws yet. -/
namespace Solcore.Prove.E2ETest.Basic
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.basic.C.contract["nothing"] as Nothing
solcore_prepare Sol.Main.basic.C.contract["something"] as Something
solcore_prepare Sol.Main.basic.C.contract["add2"] as Add2
solcore_prepare Sol.Main.basic.C.contract["add3"] as Add3
solcore_prepare Sol.Main.basic.C.contract["bxor2"] as Bxor2
solcore_prepare Sol.Main.basic.C.contract["bor2"] as Bor2
solcore_prepare Sol.Main.basic.C.contract["band2"] as Band2
solcore_prepare Sol.Main.basic.C.contract["bnot1"] as Bnot1
solcore_prepare Sol.Main.basic.C.contract["mod2"] as Mod2
solcore_prepare Sol.Main.basic.C.contract["mul2"] as Mul2
solcore_prepare Sol.Main.basic.C.contract["div2"] as Div2
solcore_prepare Sol.Main.basic.C.contract["pluseq"] as Pluseq
solcore_prepare Sol.Main.basic.C.contract["minuseq"] as Minuseq
solcore_prepare Sol.Main.basic.C.contract["timeseq"] as Timeseq
solcore_prepare Sol.Main.basic.C.contract["divideeq"] as Divideeq
solcore_prepare Sol.Main.basic.C.contract["modeq"] as Modeq
solcore_prepare Sol.Main.basic.C.contract["bxoreq"] as Bxoreq
solcore_prepare Sol.Main.basic.C.contract["bandeq"] as Bandeq
solcore_prepare Sol.Main.basic.C.contract["boreq"] as Boreq
solcore_prepare Sol.Main.basic.C.contract["bnoteq"] as Bnoteq
solcore_prepare Sol.Main.basic.C.contract["id_bytes"] as IdBytes
solcore_prepare Sol.Main.basic.C.contract["id_string"] as IdString
solcore_prepare Sol.Main.basic.C.contract["id_bytes32"] as IdBytes32
solcore_prepare Sol.Main.basic.C.contract["id_bytes4"] as IdBytes4
solcore_prepare Sol.Main.basic.C.contract["id_address"] as IdAddress
solcore_prepare Sol.Main.basic.C.contract["id_bool"] as IdBool
solcore_prepare Sol.Main.basic.C.contract["id_pair"] as IdPair
solcore_prepare Sol.Main.basic.C.contract["hidden"] as Hidden

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem nothing_returns (s : Evm.State) :
    Returns p (Nothing.body p) [] [] s .unit s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Nothing

theorem something_returns (s : Evm.State) :
    Returns p (Something.body p) [] [] s (uintValue (Word.ofNatModulo 1)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Something [uint_constructed]

theorem hidden_returns (s : Evm.State) :
    Returns p (Hidden.body p) [] [] s (uintValue (Word.ofNatModulo 42)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Hidden [uint_constructed]

theorem add2_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (Add2.body p) [] [uintValue x, uintValue y] s (uintValue (x.add y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Add2 [StdLaws.checkedResult, checkedState, ok]

theorem add2_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (Add2.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Add2 [StdLaws.checkedResult, checkedState, over]

theorem pluseq_returns (x y : Word) (s : Evm.State) (ok : AddFits x y) :
    Returns p (Pluseq.body p) [] [uintValue x, uintValue y] s (uintValue (x.add y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Pluseq [StdLaws.checkedResult, checkedState, ok]

theorem pluseq_reverts (x y : Word) (s : Evm.State) (over : ¬ AddFits x y) :
    Reverts p (Pluseq.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Pluseq [StdLaws.checkedResult, checkedState, over]

theorem minuseq_returns (x y : Word) (s : Evm.State) (ok : SubFits x y) :
    Returns p (Minuseq.body p) [] [uintValue x, uintValue y] s (uintValue (x.sub y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Minuseq [StdLaws.checkedResult, checkedState, ok]

theorem minuseq_reverts (x y : Word) (s : Evm.State) (over : ¬ SubFits x y) :
    Reverts p (Minuseq.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Minuseq [StdLaws.checkedResult, checkedState, over]

theorem mul2_returns (x y : Word) (s : Evm.State) (ok : MulFits x y Word.maximum) :
    Returns p (Mul2.body p) [] [uintValue x, uintValue y] s (uintValue (x.mul y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Mul2 [StdLaws.checkedResult, checkedState, ok]

theorem mul2_reverts (x y : Word) (s : Evm.State) (over : ¬ MulFits x y Word.maximum) :
    Reverts p (Mul2.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Mul2 [StdLaws.checkedResult, checkedState, over]

theorem timeseq_returns (x y : Word) (s : Evm.State) (ok : MulFits x y Word.maximum) :
    Returns p (Timeseq.body p) [] [uintValue x, uintValue y] s (uintValue (x.mul y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Timeseq [StdLaws.checkedResult, checkedState, ok]

theorem timeseq_reverts (x y : Word) (s : Evm.State) (over : ¬ MulFits x y Word.maximum) :
    Reverts p (Timeseq.body p) [] [uintValue x, uintValue y] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Timeseq [StdLaws.checkedResult, checkedState, over]

theorem div2_returns (x y : Word) (s : Evm.State) (nonzero : y ≠ Word.zero) :
    Returns p (Div2.body p) [] [uintValue x, uintValue y] s (uintValue (x.udiv y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Div2 [divCheckedResult, divCheckedState, nonzero]

theorem div2_reverts (x : Word) (s : Evm.State) :
    Reverts p (Div2.body p) [] [uintValue x, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Div2 [divCheckedResult, divCheckedState]

theorem divideeq_returns (x y : Word) (s : Evm.State) (nonzero : y ≠ Word.zero) :
    Returns p (Divideeq.body p) [] [uintValue x, uintValue y] s (uintValue (x.udiv y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Divideeq [divCheckedResult, divCheckedState, nonzero]

theorem divideeq_reverts (x : Word) (s : Evm.State) :
    Reverts p (Divideeq.body p) [] [uintValue x, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Divideeq [divCheckedResult, divCheckedState]

theorem mod2_returns (x y : Word) (s : Evm.State) (nonzero : y ≠ Word.zero) :
    Returns p (Mod2.body p) [] [uintValue x, uintValue y] s (uintValue (x.umod y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Mod2 [divCheckedResult, divCheckedState, nonzero]

theorem mod2_reverts (x : Word) (s : Evm.State) :
    Reverts p (Mod2.body p) [] [uintValue x, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Mod2 [divCheckedResult, divCheckedState]

theorem modeq_returns (x y : Word) (s : Evm.State) (nonzero : y ≠ Word.zero) :
    Returns p (Modeq.body p) [] [uintValue x, uintValue y] s (uintValue (x.umod y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Modeq [divCheckedResult, divCheckedState, nonzero]

theorem modeq_reverts (x : Word) (s : Evm.State) :
    Reverts p (Modeq.body p) [] [uintValue x, uintValue Word.zero] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Modeq [divCheckedResult, divCheckedState]

theorem bxor2_returns (x y : Word) (s : Evm.State) :
    Returns p (Bxor2.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitXor y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bxor2

theorem bxoreq_returns (x y : Word) (s : Evm.State) :
    Returns p (Bxoreq.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitXor y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bxoreq

theorem bor2_returns (x y : Word) (s : Evm.State) :
    Returns p (Bor2.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitOr y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bor2

theorem boreq_returns (x y : Word) (s : Evm.State) :
    Returns p (Boreq.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitOr y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Boreq

theorem band2_returns (x y : Word) (s : Evm.State) :
    Returns p (Band2.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitAnd y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Band2

theorem bandeq_returns (x y : Word) (s : Evm.State) :
    Returns p (Bandeq.body p) [] [uintValue x, uintValue y] s (uintValue (x.bitAnd y)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bandeq

theorem bnot1_returns (x : Word) (s : Evm.State) :
    Returns p (Bnot1.body p) [] [uintValue x] s (uintValue x.bitNot) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bnot1

theorem bnoteq_returns (x : Word) (s : Evm.State) :
    Returns p (Bnoteq.body p) [] [uintValue x] s (uintValue x.bitNot) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Bnoteq

theorem add3_returns (x y z : Word) (s : Evm.State) (inner : AddFits x y) (outer : AddFits z (x.add y)) :
    Returns p (Add3.body p) [] [uintValue x, uintValue y, uintValue z] s (uintValue (z.add (x.add y))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Add3 [StdLaws.checkedResult, checkedState, inner, outer]

theorem id_bytes_returns (v : Value) (s : Evm.State) :
    Returns p (IdBytes.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdBytes

theorem id_string_returns (v : Value) (s : Evm.State) :
    Returns p (IdString.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdString

theorem id_bytes4_returns (v : Value) (s : Evm.State) :
    Returns p (IdBytes4.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdBytes4

theorem id_bool_returns (v : Value) (s : Evm.State) :
    Returns p (IdBool.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdBool

theorem id_bytes32_returns (w : Word) (s : Evm.State) :
    Returns p (IdBytes32.body p) [] [bytes32Value w] s (bytes32Value w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdBytes32

theorem id_address_returns (w : Word) (s : Evm.State) :
    Returns p (IdAddress.body p) [] [addressValue w] s (addressValue w) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdAddress

theorem id_pair_returns (s : Evm.State) :
    Returns p (IdPair.body p) [] [] s (.product (uintValue (Word.ofNatModulo 7)) (uintValue (Word.ofNatModulo 11))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IdPair [uint_constructed]

end
end Solcore.Prove.E2ETest.Basic
