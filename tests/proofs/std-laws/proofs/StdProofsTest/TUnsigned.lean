import StdProofs.Unsigned

/-! `std.unsigned`'s laws at `uint16`, `uint64` and `uint128`: std's generic `gt`, `lt`, `ne` and
`maxVal` run on them, and a few laws read at literal words (an overflowing product, a shift past
the width, a dirty word). -/

namespace Solcore.Prove.StdProofsTest.TUnsigned
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (implEvidence evidenceDictionary)

set_option quotPrecheck false
local notation "U16" => TypeSystem.Ty.nominal Sol.Std.unsigned.uint16.id []
local notation "U64" => TypeSystem.Ty.nominal Sol.Std.unsigned.uint64.id []
local notation "U128" => TypeSystem.Ty.nominal Sol.Std.unsigned.uint128.id []
local notation "eqU16" => implEvidence Sol.Std.unsigned.«impl#Eq<uint16>».signature [] []
local notation "ordU16" => implEvidence Sol.Std.unsigned.«impl#Ord<uint16>».signature [] [eqU16]
local notation "eqU64" => implEvidence Sol.Std.unsigned.«impl#Eq<uint64>».signature [] []
local notation "ordU64" => implEvidence Sol.Std.unsigned.«impl#Ord<uint64>».signature [] [eqU64]
local notation "eqU128" => implEvidence Sol.Std.unsigned.«impl#Eq<uint128>».signature [] []
local notation "boundedU128" => implEvidence Sol.Std.unsigned.«impl#Bounded<uint128>».signature [] []

-- std's generic callers run on the width's registered laws.
solcore_derive Sol.Std.std.gt.definition as GtU16 at [U16] with evidenceDictionary [ordU16, eqU16]
  | (a b : Word) => [u16Value a, u16Value b] yields (.ok (.bool (decide (a > b)))) leaving id

solcore_derive Sol.Std.std.lt.definition as LtU64 at [U64] with evidenceDictionary [ordU64, eqU64]
  | (a b : Word) => [u64Value a, u64Value b] yields (.ok (.bool (decide (b > a)))) leaving id

solcore_derive Sol.Std.std.ne.definition as NeU128 at [U128] with evidenceDictionary [eqU128]
  | (a b : Word) => [u128Value a, u128Value b] yields (.ok (.bool (decide (a ≠ b)))) leaving id

solcore_derive Sol.Std.std.maxVal.definition as MaxU128 at [U128] with evidenceDictionary [boundedU128]
  | => [] yields (.ok (u128Value u128Max)) leaving id

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `300 * 300` does not fit 16 bits: `uint16`'s `*` reverts with `Panic(0x11)`. -/
example (h : Heap) :
    CallOutcome (invokeBody p (U16Mul.body p) [] [u16Value (Word.ofNatModulo 300), u16Value (Word.ofNatModulo 300)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := U16Mul.law ext (Word.ofNatModulo 300) (Word.ofNatModulo 300) h
  rw [show decide (MulFits (Word.ofNatModulo 300) (Word.ofNatModulo 300) u16Max) = false by decide] at run
  exact run

/-- `200 * 300` fits 16 bits. -/
example (h : Heap) :
    CallOutcome (invokeBody p (U16Mul.body p) [] [u16Value (Word.ofNatModulo 200), u16Value (Word.ofNatModulo 300)]) h
      (.ok (u16Value (Word.ofNatModulo 60000))) h.evm := by
  have run := U16Mul.law ext (Word.ofNatModulo 200) (Word.ofNatModulo 300) h
  rw [show decide (MulFits (Word.ofNatModulo 200) (Word.ofNatModulo 300) u16Max) = true by decide,
    show (Word.ofNatModulo 200).mul (Word.ofNatModulo 300) = Word.ofNatModulo 60000 by decide] at run
  exact run

/-- At `uint128` a `+` past `2^128 - 1` reverts, though the word does not wrap. -/
example (h : Heap) :
    CallOutcome (invokeBody p (U128Add.body p) [] [u128Value u128Max, u128Value (Word.ofNatModulo 1)]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  have run := U128Add.law ext u128Max (Word.ofNatModulo 1) h
  rw [show decide (U128Fits u128Max (Word.ofNatModulo 1)) = false by decide] at run
  exact run

/-- `1 << 9` at `uint16` by a `uint128` amount is `512`; at `uint8` the bit leaves the width. -/
example (h : Heap) :
    CallOutcome (invokeBody p (U16ShlU128.body p) U16ShlU128.evidence
      [u16Value (Word.ofNatModulo 1), u128Value (Word.ofNatModulo 9)]) h
      (.ok (u16Value (Word.ofNatModulo 512))) h.evm := by
  have shifted : ((Word.ofNatModulo 1).shiftLeft (Word.ofNatModulo 9)).bitAnd u16Max = Word.ofNatModulo 512 := by
    decide
  have run := U16ShlU128.law ext (Word.ofNatModulo 1) (Word.ofNatModulo 9) h
  rw [shifted] at run
  exact run

example (h : Heap) :
    CallOutcome (invokeBody p (U8ShlU128.body p) U8ShlU128.evidence
      [u8Value (Word.ofNatModulo 1), u128Value (Word.ofNatModulo 9)]) h (.ok (u8Value Word.zero)) h.evm := by
  have shifted : ((Word.ofNatModulo 1).shiftLeft (Word.ofNatModulo 9)).bitAnd u8Max = Word.zero := by decide
  have run := U8ShlU128.law ext (Word.ofNatModulo 1) (Word.ofNatModulo 9) h
  rw [shifted] at run
  exact run

/-- `uint16`'s `Typedef.abs` of `0x10000` reverts with `DirtyHigherBitsForInteger()`. -/
example (h : Heap) :
    CallOutcome (invokeBody p (U16Abs.body p) [] [.word (Word.ofNatModulo 0x10000)]) h
      (.error (.fault (.halted (.revert [0x6c, 0xc5, 0x4a, 0x63])))) (errorState dirtyInteger h.evm) := by
  have run := U16Abs.law ext (Word.ofNatModulo 0x10000) h
  rw [show decide (U16Clean (Word.ofNatModulo 0x10000)) = false by decide] at run
  simpa [guardedResult, guardedState] using run
end

#print axioms GtU16.law
#print axioms LtU64.law
#print axioms NeU128.law
#print axioms MaxU128.law
#print axioms U64Decode.law
#print axioms U32Store.law
#print axioms U128ShrWord.law
end Solcore.Prove.StdProofsTest.TUnsigned
