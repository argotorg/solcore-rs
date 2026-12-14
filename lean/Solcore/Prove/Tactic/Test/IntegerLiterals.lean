import Solcore.Prove.Tactic.Test.Library

/-! Integer literals at a program's type, on the tactic tests' std.

`fixtures/literals/literal.sol` is the source, module `literal` of the library `literals`;
`fixtures/literals.sol` only imports it, so that the compiler writes the library's document. Its
literals are at `int8`, a type with an `Int` impl: the loader reads each as `fromIntegerLiteral`,
which runs `int8`'s `fromInteger` on the literal's integer. `seven` and `tooBig` run by one
`solcore_run` on their prepared facts, through `Library`'s laws of `int8`'s `fromInteger`: `7` is
in range, `200` reverts. `isOne` matches against the literal `1` at `int8`, a pattern the loader
still leaves out. The rest have 3, 5, 10, 64 hexadecimal and 78 decimal digits, at `word`,
`integer` and `int8`: each value fact has a numeral on its right side, whatever the digit count.
The negative ones, `-32768` at `integer` and `-100` and `-200` at `int8`, load with their spelling
and run as the positive ones do. `constantWord` has no parameter and no callee, so its run
allocates no cell: `solcore_run` closes the empty suffix (`self_eq_append_cells`). `isOneWord`
matches a `word` against `1`: a miss is decided on the two numerals (`wordNumeralEq`). The compiler
writes a hexadecimal literal in decimal, so that spelling, and a negative one of 78 digits, are
checked at the end on hand-built literals. To regenerate, run the pinned compiler in `fixtures/`:
`solcore --std-root base --lib literals=literals --emit-sail -o OUT literals.sol`; copy
`OUT/literals.sail.json` to `literals.sail.json` and update the hash below. -/

solcore_load_project Sol.TestLiteral from "fixtures/literals.sail.json"
  hash "510d4c4b5cfd04f3569c795640f723c8906911563acedc6dff7bfcaff90e13a2"

namespace Solcore.Prove.Tactic.Test.IntegerLiterals
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestLiteral.literal.seven.definition as Seven
solcore_prepare Sol.TestLiteral.literal.tooBig.definition as TooBig
solcore_prepare Sol.TestLiteral.literal.threeDigits.definition as ThreeDigits
solcore_prepare Sol.TestLiteral.literal.fiveDigits.definition as FiveDigits
solcore_prepare Sol.TestLiteral.literal.tenDigits.definition as TenDigits
solcore_prepare Sol.TestLiteral.literal.hexDigits.definition as HexDigits
solcore_prepare Sol.TestLiteral.literal.longInteger.definition as LongInteger
solcore_prepare Sol.TestLiteral.literal.tenTooBig.definition as TenTooBig
solcore_prepare Sol.TestLiteral.literal.hexTooBig.definition as HexTooBig
solcore_prepare Sol.TestLiteral.literal.negativeInteger.definition as NegativeInteger
solcore_prepare Sol.TestLiteral.literal.negativeSmall.definition as NegativeSmall
solcore_prepare Sol.TestLiteral.literal.negativeTooBig.definition as NegativeTooBig
solcore_prepare Sol.TestLiteral.literal.constantWord.definition as ConstantWord
solcore_prepare Sol.TestLiteral.literal.isOneWord.definition as IsOneWord

section
open Tactic
variable {p : Program} (ext : Sol.TestLiteral.program.Extends p)
include ext

theorem seven_law (h : Heap) :
    CallOutcome (applyFunction p Seven.instantiation [] []) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo 7))) h.evm := by
  solcore_run Seven

theorem tooBig_law (h : Heap) :
    CallOutcome (applyFunction p TooBig.instantiation [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run TooBig

theorem threeDigits_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p ThreeDigits.instantiation [] [.word x]) h
      (.ok (.word (Word.ofNatModulo 255))) h.evm := by
  solcore_run ThreeDigits

theorem fiveDigits_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p FiveDigits.instantiation [] [.word x]) h
      (.ok (.word (Word.ofNatModulo 65535))) h.evm := by
  solcore_run FiveDigits

theorem tenDigits_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p TenDigits.instantiation [] [.word x]) h
      (.ok (.word (Word.ofNatModulo 4294967295))) h.evm := by
  solcore_run TenDigits

theorem hexDigits_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p HexDigits.instantiation [] [.word x]) h
      (.ok (.word (Word.ofNatModulo
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) h.evm := by
  solcore_run HexDigits

theorem longInteger_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p LongInteger.instantiation [] [.word x]) h
      (.ok (.integer 57896044618658097711785492504343953926634992332820282019728792003956564819968))
      h.evm := by
  solcore_run LongInteger

theorem tenTooBig_law (h : Heap) :
    CallOutcome (applyFunction p TenTooBig.instantiation [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run TenTooBig

theorem hexTooBig_law (h : Heap) :
    CallOutcome (applyFunction p HexTooBig.instantiation [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run HexTooBig

theorem negativeInteger_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p NegativeInteger.instantiation [] [.word x]) h
      (.ok (.integer (-32768))) h.evm := by
  solcore_run NegativeInteger

theorem negativeSmall_law (h : Heap) :
    CallOutcome (applyFunction p NegativeSmall.instantiation [] []) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo (-100)))) h.evm := by
  solcore_run NegativeSmall

theorem negativeTooBig_law (h : Heap) :
    CallOutcome (applyFunction p NegativeTooBig.instantiation [] []) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run NegativeTooBig

theorem constantWord_law (h : Heap) :
    CallOutcome (applyFunction p ConstantWord.instantiation [] []) h
      (.ok (.word (Word.ofNatModulo 255))) h.evm := by
  solcore_run ConstantWord

theorem isOneWord_hit (h : Heap) :
    CallOutcome (applyFunction p IsOneWord.instantiation [] [.word (Word.ofNatModulo 1)]) h
      (.ok (.word (Word.ofNatModulo 7))) h.evm := by
  solcore_run IsOneWord

theorem isOneWord_miss (h : Heap) :
    CallOutcome (applyFunction p IsOneWord.instantiation [] [.word (Word.ofNatModulo 2)]) h
      (.ok (.word (Word.ofNatModulo 8))) h.evm := by
  solcore_run IsOneWord

theorem isOneWord_miss_zero (h : Heap) :
    CallOutcome (applyFunction p IsOneWord.instantiation [] [.word (Word.ofNatModulo 0)]) h
      (.ok (.word (Word.ofNatModulo 8))) h.evm := by
  solcore_run IsOneWord

theorem isOneWord_miss_wraps (h : Heap) :
    CallOutcome (applyFunction p IsOneWord.instantiation []
        [.word (Word.ofNatModulo (2 ^ 256 + 2))]) h
      (.ok (.word (Word.ofNatModulo 8))) h.evm := by
  solcore_run IsOneWord

end

/-! Spellings on hand-built literals: 64 hexadecimal digits and a negative one of 78 digits, which
no loaded body has, and `-32768` at `integer`.
Each value fact is made as the preparation makes it (`Helpers.integerLiteralValue`), a numeral
inside the value, and checked by the kernel's `rfl`. -/

def hexLiteral : Syntax.CoreLiteralValue :=
  .hexadecimal "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
def hexResolution : IntegerLiteralResolution :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935,
    .constructor (.builtin .word), ⟨0⟩⟩
def negativeLiteral : Syntax.CoreLiteralValue := .decimal "-32768"
def negativeResolution : IntegerLiteralResolution :=
  ⟨32768, .constructor (.builtin .integer), ⟨0⟩⟩
def negativeLongLiteral : Syntax.CoreLiteralValue :=
  .decimal "-57896044618658097711785492504343953926634992332820282019728792003956564819968"
def negativeLongResolution : IntegerLiteralResolution :=
  ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968,
    .constructor (.builtin .word), ⟨0⟩⟩

open Lean Meta in
/--
info: hexValue: Value.word (Word.ofNatModulo 115792089237316195423570985008687907853269984665640564039457584007913129639935)
---
info: negativeValue: Value.integer (Int.negSucc 32767)
---
info: negativeLongValue: Value.word
  (Word.ofNatModulo 57896044618658097711785492504343953926634992332820282019728792003956564819968)
-/
#guard_msgs in
run_meta do
  for (name, literal, res) in [(`hexValue, ``hexLiteral, ``hexResolution),
      (`negativeValue, ``negativeLiteral, ``negativeResolution),
      (`negativeLongValue, ``negativeLongLiteral, ``negativeLongResolution)] do
    let some v ← Tactic.Helpers.integerLiteralValue (mkConst literal) (mkConst res)
      | throwError "{name}: no value"
    let some' ← mkSome (mkConst ``Value) v
    let op := mkApp2 (mkConst ``integerLiteralValue?) (mkConst literal) (mkConst res)
    Load.addFact (`Solcore.Prove.Tactic.Test.IntegerLiterals ++ name) (← mkEq op some')
      (← mkEqRefl some')
    logInfo m!"{name}: {v}"

example : integerLiteralValue? hexLiteral hexResolution = some (.word (Word.ofNatModulo
    115792089237316195423570985008687907853269984665640564039457584007913129639935)) := hexValue

/--
info: body literals:literal.isOne: a literal pattern at a type that is not builtin
-/
#guard_msgs in
#solcore_left_out Sol.TestLiteral

#solcore_check_axioms seven_law tooBig_law threeDigits_law fiveDigits_law tenDigits_law
  hexDigits_law longInteger_law tenTooBig_law hexTooBig_law negativeInteger_law negativeSmall_law
  negativeTooBig_law constantWord_law isOneWord_hit isOneWord_miss isOneWord_miss_zero
  isOneWord_miss_wraps hexValue negativeValue negativeLongValue

end Solcore.Prove.Tactic.Test.IntegerLiterals
