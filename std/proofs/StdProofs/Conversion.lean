import StdProofs.Arithmetic
import StdProofs.Derive
import StdProofs.Base.AtEntry

/-! Conversions and checks: `and`, `checkedIntegerWord`, `Int.fromInteger` at `int8` and
`uint256`, and the checking constructors `address(w)` and `bytes4(w)` with `address`'s
`Typedef.abs`: a clean word gives the value, a dirty one reverts with the four bytes of the custom
error (`require`, `revertWithError`), as `guardedResult` gives it. Each checking constructor
shares its name with its type, and loads under `….function`. The integer widths' constructors
and their other `Int.fromInteger`s are `Unsigned`'s and `Signed`'s. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.and.definition as AndBool
solcore_prepare Sol.Std.std.checkedIntegerWord.definition as CheckedIntegerWord
solcore_prepare Sol.Std.signed.«impl#Int<int8>».fromInteger.definition as Int8FromInteger
solcore_prepare Sol.Std.std.«impl#Int<uint256>».fromInteger.definition as UintFromInteger

solcore_prepare Sol.Std.std.bandWord.definition as BandWord
solcore_prepare Sol.Std.std.«impl#BitAnd<word>».band.definition as WordBand
solcore_prepare Sol.Std.std.revertWithError.definition as RevertWithError
solcore_prepare Sol.Std.std.require.definition as Require
solcore_prepare Sol.Std.std.address.function.definition as AddressOf
solcore_prepare Sol.Std.std.bytes4.function.definition as Bytes4Of
solcore_prepare Sol.Std.std.«impl#Typedef<address,word>».abs.definition as AddressAbs

/-- `Error(selector)`, with its types as a body builds them. -/
noncomputable abbrev errorValue (selector : Word) : Value :=
  .constructed ⟨⟨Sol.Std.std.Error.id, 0⟩, [], [.constructor (.builtin .word)],
    .constructor (.declaration Sol.Std.std.Error.id)⟩ [.word selector]

/-- The revert data of `revertWithError(Error(selector))`: the word's last four bytes. -/
def errorBytes (selector : Word) : Evm.Bytes := (Evm.wordBytes selector).drop 28

/-- Memory after `revertWithError` wrote the selector's word at 0. -/
def errorState (selector : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 selector, memorySize := max s.memorySize 32 }

private theorem error_read (mem : Nat → Evm.Byte) (selector : Word) :
    Evm.readBytes (Evm.writeWord mem 0 selector) 28 4 = errorBytes selector := by
  apply List.ext_getElem
  · simp [errorBytes, Evm.readBytes]
  · intro i left _
    have inside : i < 4 := by simpa [Evm.readBytes] using left
    simp [errorBytes, Evm.readBytes, Evm.writeWord, Evm.writeBytes]
    rw [dite_eq_left (by omega)]

/-- What a checked constructor gives: the value for a clean word, else a revert with the
error's four bytes. -/
def guardedResult (clean : Bool) (v : Value) (selector : Word) : Except Stop Value :=
  if clean then .ok v else .error (.fault (.halted (.revert (errorBytes selector))))
def guardedState (clean : Bool) (selector : Word) (s : Evm.State) : Evm.State :=
  if clean then s else errorState selector s

/-- `DirtyHigherBitsForInteger()`, `DirtyHigherBitsForAddress()`, `DirtyPaddingForBytes4()`. -/
def dirtyInteger : Word := Word.ofNatModulo 0x6cc54a63
def dirtyAddress : Word := Word.ofNatModulo 0x7cc04fa7
def dirtyBytes4 : Word := Word.ofNatModulo 0xf8eff6b3

noncomputable abbrev bytes4Value (w : Word) : Value :=
  .constructed ⟨⟨Sol.Std.std.bytes4.id, 0⟩, [], [.word], TypeSystem.Ty.nominal Sol.Std.std.bytes4.id []⟩ [.word w]

/-- The word is an `address`: no bit above the low 160. -/
abbrev AddressClean (w : Word) : Prop := w.shiftRight (Word.ofNatModulo 160) = Word.zero
/-- The word is a `bytes4`: no bit above the low 32. -/
abbrev Bytes4Clean (w : Word) : Prop := w.shiftRight (Word.ofNatModulo 32) = Word.zero

/-- `AddressClean` as a bound: the word is below `2^160`. -/
theorem addressClean_iff (w : Word) : AddressClean w ↔ w.val < 2^160 := by
  rw [AddressClean, Word.shiftRight, ite_eq_left (by decide), Fin.ext_iff, Fin.shiftRight_val,
    Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (by decide)

/-- The model's `CALLER` is masked to 160 bits (`Evm.caller s = address160 s.call.caller`), so
the caller is always a clean address. -/
theorem caller_clean (s : Evm.State) : AddressClean (Evm.caller s) := by
  have bound : (Evm.caller s).val < 2^160 := by
    unfold Evm.caller Evm.address160
    simp only [Core.Word.ofNatModulo]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
  exact (addressClean_iff _).mpr bound

/-- A run uses this rule to decide the check in `address(0)`. -/
@[solcore_eval] theorem addressClean_zero : AddressClean Word.zero = True := eq_true (by decide)

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem and_law (a b : Bool) (h : Heap) :
    CallOutcome (applyFunction p AndBool.instantiation [] [.bool a, .bool b]) h (.ok (.bool (a && b))) h.evm := by
  cases a <;> cases b <;> solcore_run AndBool

@[solcore_law] theorem checkedIntegerWord_law (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p CheckedIntegerWord.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run CheckedIntegerWord [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

@[solcore_law] theorem checkedIntegerWord_overflow (n lo hi : Int) (h : Heap) (out : n < lo ∨ hi < n) :
    CallOutcome (applyFunction p CheckedIntegerWord.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  by_cases below : n < lo
  · solcore_run CheckedIntegerWord [below, arithmeticCode]
  · solcore_run CheckedIntegerWord [below, out.resolve_left below, arithmeticCode]

@[solcore_law] theorem int8_fromInteger_law (n : Int) (h : Heap) (lo : -128 ≤ n) (hi : n ≤ 127) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (nominalWord Sol.Std.signed.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [lo, hi, nominalWord]

@[solcore_law] theorem int8_fromInteger_overflow (n : Int) (h : Heap) (out : n < -128 ∨ 127 < n) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  solcore_run Int8FromInteger [out]

/-- `uint256`'s `fromInteger`, which a literal at a type parameter runs when the parameter is
`uint256`: in range, the value holding the
integer's word. -/
@[solcore_law] theorem UintFromInteger.law (n : Int) (h : Heap) (lower : 0 ≤ n)
    (upper : n ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935) :
    CallOutcome (invokeBody p (UintFromInteger.body p) [] [.integer n]) h
      (.ok (uintValue (Word.ofIntModulo n))) h.evm := by
  solcore_run UintFromInteger [lower, upper, uintValue]

/-- Outside `uint256`'s range, `fromInteger` reverts with `Panic(0x11)`. -/
@[solcore_law] theorem UintFromInteger.overflow (n : Int) (h : Heap)
    (out : n < 0 ∨ 115792089237316195423570985008687907853269984665640564039457584007913129639935 < n) :
    CallOutcome (invokeBody p (UintFromInteger.body p) [] [.integer n]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode h.evm) := by
  solcore_run UintFromInteger [out]

theorem int8_fromInteger_returns (n : Int) (s : Evm.State) (lo : -128 ≤ n) (hi : n ≤ 127) :
    Returns p (Int8FromInteger.body p) [] [.integer n] s
      (nominalWord Sol.Std.signed.int8.id (Word.ofIntModulo n)) s := by
  solcore_project Int8FromInteger

theorem int8_fromInteger_reverts (n : Int) (s : Evm.State) (out : n < -128 ∨ 127 < n) :
    Reverts p (Int8FromInteger.body p) [] [.integer n] s (panicBytes arithmeticCode) := by
  solcore_project Int8FromInteger

@[solcore_law] theorem bandWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p BandWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitAnd b))) h.evm := by
  solcore_run BandWord

@[solcore_law] theorem wordBand_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordBand.body p) [] [.word a, .word b]) h
      (.ok (.word (a.bitAnd b))) h.evm := by
  solcore_run WordBand

@[solcore_law] theorem revert_28_4 (h : Heap) :
    CallOutcome (applyFunction p OpRevert.instantiation [] [.word (Word.ofNatModulo 28), .word (Word.ofNatModulo 4)]) h
      (.error (.fault (.halted (.revert (Evm.readBytes h.evm.memory 28 4)))))
      {h.evm with memorySize := max h.evm.memorySize 32} := by
  apply OpcodeLaw.revertOp ext
  rfl

@[solcore_law] theorem revertWithError_law (selector : Word) (h : Heap) :
    CallOutcome (applyFunction p RevertWithError.instantiation [] [errorValue selector]) h
      (.error (.fault (.halted (.revert (errorBytes selector))))) (errorState selector h.evm) := by
  solcore_run RevertWithError [error_read, errorState, Nat.max_assoc]

@[solcore_law] theorem require_law (cond : Bool) (selector : Word) (h : Heap) :
    CallOutcome (applyFunction p Require.instantiation [] [.bool cond, errorValue selector]) h
      (guardedResult cond .unit selector) (guardedState cond selector h.evm) := by
  cases cond <;> solcore_run Require [guardedResult, guardedState]

@[solcore_law] theorem addressOf_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p AddressOf.instantiation [] [.word w]) h
      (guardedResult (decide (AddressClean w)) (addressValue w) dirtyAddress)
      (guardedState (decide (AddressClean w)) dirtyAddress h.evm) := by
  by_cases clean : AddressClean w <;>
    solcore_run AddressOf [guardedResult, guardedState, AddressClean, clean, dirtyAddress, addressValue, nominalWord]

@[solcore_law] theorem bytes4Of_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p Bytes4Of.instantiation [] [.word w]) h
      (guardedResult (decide (Bytes4Clean w)) (bytes4Value w) dirtyBytes4)
      (guardedState (decide (Bytes4Clean w)) dirtyBytes4 h.evm) := by
  by_cases clean : Bytes4Clean w <;>
    solcore_run Bytes4Of [guardedResult, guardedState, Bytes4Clean, clean, dirtyBytes4]

theorem addressOf_returns (w : Word) (s : Evm.State) (clean : AddressClean w) :
    Returns p (AddressOf.body p) [] [.word w] s (addressValue w) s := by
  solcore_project AddressOf [guardedResult, guardedState, clean]

theorem addressOf_reverts (w : Word) (s : Evm.State) (dirty : ¬ AddressClean w) :
    Reverts p (AddressOf.body p) [] [.word w] s (errorBytes dirtyAddress) := by
  solcore_project AddressOf [guardedResult, guardedState, dirty]

theorem bytes4Of_returns (w : Word) (s : Evm.State) (clean : Bytes4Clean w) :
    Returns p (Bytes4Of.body p) [] [.word w] s (bytes4Value w) s := by
  solcore_project Bytes4Of [guardedResult, guardedState, clean]

theorem bytes4Of_reverts (w : Word) (s : Evm.State) (dirty : ¬ Bytes4Clean w) :
    Reverts p (Bytes4Of.body p) [] [.word w] s (errorBytes dirtyBytes4) := by
  solcore_project Bytes4Of [guardedResult, guardedState, dirty]

@[solcore_law] theorem addressAbs_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (AddressAbs.body p) [] [.word w]) h
      (guardedResult (decide (AddressClean w)) (addressValue w) dirtyAddress)
      (guardedState (decide (AddressClean w)) dirtyAddress h.evm) := by
  by_cases clean : AddressClean w <;> solcore_run AddressAbs [guardedResult, guardedState, AddressClean, clean]

theorem and_returns (a b : Bool) (s : Evm.State) :
    Returns p (AndBool.body p) [] [.bool a, .bool b] s (.bool (a && b)) s := by
  solcore_project AndBool

end

@[simp] theorem dirtyInteger_bytes : errorBytes dirtyInteger = [0x6c, 0xc5, 0x4a, 0x63] := by decide +kernel
@[simp] theorem dirtyAddress_bytes : errorBytes dirtyAddress = [0x7c, 0xc0, 0x4f, 0xa7] := by decide +kernel
@[simp] theorem dirtyBytes4_bytes : errorBytes dirtyBytes4 = [0xf8, 0xef, 0xf6, 0xb3] := by decide +kernel

open Determinism AtEntry

/-- Every run of `and(x, y)` returns `x && y` and leaves the state as it was. -/
theorem and_every (x y : Bool) (s : Evm.State) :
    EntryReturns std (AndBool.body std) [] [.bool x, .bool y] s (.bool (x && y)) s :=
  Returns.atEntry catalog (std_function_frame AndBool) rfl (and_returns (.refl _) x y s)

/-- When no bit of `w` is above the low 160, every run of `address(w)` returns the value holding `w` and leaves the state. -/
theorem addressOf_every (w : Word) (s : Evm.State) (clean : AddressClean w) :
    EntryReturns std (AddressOf.body std) [] [.word w] s (addressValue w) s :=
  Returns.atEntry catalog (std_function_frame AddressOf) rfl (addressOf_returns (.refl _) w s clean)

/-- Otherwise every run of `address(w)` reverts with the four bytes of `DirtyHigherBitsForAddress()`: `0x7cc04fa7`. -/
theorem addressOf_dirty_every (w : Word) (s : Evm.State) (dirty : ¬ AddressClean w) :
    EntryRevertsExact std (AddressOf.body std) [] [.word w] s [0x7c, 0xc0, 0x4f, 0xa7] := by
  have run := Reverts.atEntryExact catalog (std_function_frame AddressOf) rfl (addressOf_reverts (.refl _) w s dirty)
  rwa [dirtyAddress_bytes] at run

/-- When no bit of `w` is above the low 32, every run of `bytes4(w)` returns the value holding `w` and leaves the state. -/
theorem bytes4Of_every (w : Word) (s : Evm.State) (clean : Bytes4Clean w) :
    EntryReturns std (Bytes4Of.body std) [] [.word w] s (bytes4Value w) s :=
  Returns.atEntry catalog (std_function_frame Bytes4Of) rfl (bytes4Of_returns (.refl _) w s clean)

/-- Otherwise every run of `bytes4(w)` reverts with the four bytes of `DirtyPaddingForBytes4()`: `0xf8eff6b3`. -/
theorem bytes4Of_dirty_every (w : Word) (s : Evm.State) (dirty : ¬ Bytes4Clean w) :
    EntryRevertsExact std (Bytes4Of.body std) [] [.word w] s [0xf8, 0xef, 0xf6, 0xb3] := by
  have run := Reverts.atEntryExact catalog (std_function_frame Bytes4Of) rfl (bytes4Of_reverts (.refl _) w s dirty)
  rwa [dirtyBytes4_bytes] at run


end Solcore.Prove.StdLaws
