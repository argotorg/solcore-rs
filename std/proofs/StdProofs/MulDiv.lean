import StdProofs.Arithmetic
import StdProofs.Base.AtEntry
import StdProofs.Base.Words
import StdProofs.Conversion

/-! Checked `*`, `/` and `%`: `uMulChecked` at any bound, `uDivChecked`, `uModChecked`, and
`uint256`'s `*`, `/` and `%`; and `addmod` and `mulmod` at `uint256`, which revert on a zero
modulus. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.std.uMulChecked.definition as CheckedMul
solcore_prepare Sol.Std.std.uDivChecked.definition as CheckedDiv
solcore_prepare Sol.Std.std.uModChecked.definition as CheckedMod
solcore_prepare Sol.Std.std.«impl#Mul<uint256>».mul.definition as UintMul
solcore_prepare Sol.Std.std.«impl#Div<uint256>».div.definition as UintDiv
solcore_prepare Sol.Std.std.«impl#Mod<uint256>».mod.definition as UintMod
solcore_prepare Sol.Std.std.addmod.definition as StdAddmod
solcore_prepare Sol.Std.std.mulmod.definition as StdMulmod

/-- `AddModWithZero()` and `MulModWithZero()`. -/
def addModWithZero : Word := Word.ofNatModulo 0x7125cbb9
def mulModWithZero : Word := Word.ofNatModulo 0xdaea23b9

/-- The product is at most `m`. Since `m < 2^256`, it did not wrap. -/
abbrev MulFits (a b m : Word) : Prop := a.val * b.val ≤ m.val

/-- `uMulChecked`'s wrap test: for `a ≠ 0`, the wrapped product divided by `a` gives `b` back
exactly when the product is below `2^256`. -/
theorem mul_udiv_iff (a b : Word) (nonzero : a ≠ Word.zero) :
    (a.mul b).udiv a = b ↔ a.val * b.val < Core.wordModulus := by
  have pos : 0 < a.val := Nat.pos_of_ne_zero fun z => nonzero (Fin.ext z)
  have quotient : ((a.mul b).udiv a).val = a.val * b.val % Core.wordModulus / a.val := by
    simp [Word.udiv, Word.mul, Nat.ne_of_gt pos, Fin.div_val, Fin.val_mul]
  rw [Fin.ext_iff, quotient]
  rcases Nat.lt_or_ge (a.val * b.val) Core.wordModulus with fits | over
  · simp [Nat.mod_eq_of_lt fits, Nat.mul_div_cancel_left b.val pos, fits]
  · refine iff_of_false (fun same => ?_) (Nat.not_lt.mpr over)
    have low := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq same.symm)
    have below := Nat.mod_lt (a.val * b.val) (show 0 < Core.wordModulus by decide)
    rw [Nat.mul_comm] at low
    omega

/-- A division by zero panics with code 0x12, as `checkedResult` and `checkedState` give 0x11. -/
def divisionCode := Word.ofNatModulo 18
def divCheckedResult (nonzero : Bool) (v : Value) : Except Stop Value :=
  if nonzero then .ok v else .error (.fault (.halted (.revert (panicBytes divisionCode))))
def divCheckedState (nonzero : Bool) (s : Evm.State) : Evm.State :=
  if nonzero then s else panicState divisionCode s

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem checkedMul_law (a b m : Word) (h : Heap) :
    let fits := decide (MulFits a b m)
    CallOutcome (applyFunction p CheckedMul.instantiation [] [.word a, .word b, .word m]) h
      (checkedResult fits (.word (a.mul b))) (checkedState fits h.evm) := by
  dsimp only
  by_cases zero : a = Word.zero
  · subst zero
    have fits : MulFits Word.zero b m := by simp [MulFits, Word.zero]
    solcore_run CheckedMul [iszero_eq_flagWord, word_zero_mul, fits, checkedResult, checkedState]
  · have branch : (!decide ((a.mul b).udiv a = b) || decide (m < a.mul b)) = !decide (MulFits a b m) := by
      rcases Nat.lt_or_ge (a.val * b.val) Core.wordModulus with fits | over
      · have product : (a.mul b).val = a.val * b.val := by
          simp [Word.mul, Fin.val_mul, Nat.mod_eq_of_lt fits]
        simp [(mul_udiv_iff a b zero).mpr fits, Fin.lt_def, product, MulFits, ← decide_not, Nat.not_le]
      · have wrapped : ¬ (a.mul b).udiv a = b := fun same =>
          Nat.not_lt.mpr over ((mul_udiv_iff a b zero).mp same)
        simp [wrapped, MulFits, Nat.lt_of_lt_of_le m.isLt over]
    by_cases ok : MulFits a b m <;>
      solcore_run CheckedMul [iszero_eq_flagWord, zero, branch, ok, checkedResult, checkedState, arithmeticCode]

@[solcore_law] theorem checkedDiv_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p CheckedDiv.instantiation [] [.word a, .word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word (a.udiv b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;>
    solcore_run CheckedDiv [iszero_eq_flagWord, zero, divCheckedResult, divCheckedState, divisionCode]

@[solcore_law] theorem checkedMod_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p CheckedMod.instantiation [] [.word a, .word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word (a.umod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;>
    solcore_run CheckedMod [iszero_eq_flagWord, zero, divCheckedResult, divCheckedState, divisionCode]

@[solcore_law] theorem uintMul_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintMul.body p) [] [uintValue a, uintValue b]) h
      (checkedResult (decide (MulFits a b Word.maximum)) (uintValue (a.mul b)))
      (checkedState (decide (MulFits a b Word.maximum)) h.evm) := by
  by_cases ok : MulFits a b Word.maximum <;> solcore_run UintMul [checkedResult, checkedState, ok]

@[solcore_law] theorem uintDiv_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintDiv.body p) [] [uintValue a, uintValue b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (uintValue (a.udiv b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UintDiv [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem uintMod_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintMod.body p) [] [uintValue a, uintValue b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (uintValue (a.umod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;> solcore_run UintMod [divCheckedResult, divCheckedState, zero]

@[solcore_law] theorem std_addmod_law (x y k : Word) (h : Heap) :
    CallOutcome (applyFunction p StdAddmod.instantiation [] [uintValue x, uintValue y, uintValue k]) h
      (guardedResult (decide (k ≠ Word.zero)) (uintValue (x.addMod y k)) addModWithZero)
      (guardedState (decide (k ≠ Word.zero)) addModWithZero h.evm) := by
  by_cases zero : k = Word.zero
  · solcore_run StdAddmod [uint_constructed, zero, guardedResult, guardedState, addModWithZero]
  · solcore_run StdAddmod [uint_constructed, zero, guardedResult, guardedState]

@[solcore_law] theorem std_mulmod_law (x y k : Word) (h : Heap) :
    CallOutcome (applyFunction p StdMulmod.instantiation [] [uintValue x, uintValue y, uintValue k]) h
      (guardedResult (decide (k ≠ Word.zero)) (uintValue (x.mulMod y k)) mulModWithZero)
      (guardedState (decide (k ≠ Word.zero)) mulModWithZero h.evm) := by
  by_cases zero : k = Word.zero
  · solcore_run StdMulmod [uint_constructed, zero, guardedResult, guardedState, mulModWithZero]
  · solcore_run StdMulmod [uint_constructed, zero, guardedResult, guardedState]

theorem uintMul_returns (a b : Word) (s : Evm.State) (ok : MulFits a b Word.maximum) :
    Returns p (UintMul.body p) [] [uintValue a, uintValue b] s (uintValue (a.mul b)) s := by
  solcore_project UintMul [checkedResult, checkedState, ok]

theorem uintMul_reverts (a b : Word) (s : Evm.State) (over : ¬ MulFits a b Word.maximum) :
    Reverts p (UintMul.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  solcore_project UintMul [checkedResult, checkedState, over]

theorem uintDiv_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (UintDiv.body p) [] [uintValue a, uintValue b] s (uintValue (a.udiv b)) s := by
  solcore_project UintDiv [divCheckedResult, divCheckedState, nonzero]

theorem uintDiv_reverts (a b : Word) (s : Evm.State) (zero : b = Word.zero) :
    Reverts p (UintDiv.body p) [] [uintValue a, uintValue b] s (panicBytes divisionCode) := by
  solcore_project UintDiv [divCheckedResult, divCheckedState, zero]

theorem uintMod_returns (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    Returns p (UintMod.body p) [] [uintValue a, uintValue b] s (uintValue (a.umod b)) s := by
  solcore_project UintMod [divCheckedResult, divCheckedState, nonzero]

theorem uintMod_reverts (a b : Word) (s : Evm.State) (zero : b = Word.zero) :
    Reverts p (UintMod.body p) [] [uintValue a, uintValue b] s (panicBytes divisionCode) := by
  solcore_project UintMod [divCheckedResult, divCheckedState, zero]
end

open Determinism AtEntry

private theorem mulFrame : FrameAdmitted std (UintMul.body std).context (UintMul.body std).source :=
  std_method_frame Sol.Std.std.«impl#Mul<uint256>».signature Sol.Std.std.«impl#Mul<uint256>».mul.signature
    Sol.Std.std.Mul.signature Sol.Std.std.«impl#Mul<uint256>».mul.definition 0

private theorem divFrame : FrameAdmitted std (UintDiv.body std).context (UintDiv.body std).source :=
  std_method_frame Sol.Std.std.«impl#Div<uint256>».signature Sol.Std.std.«impl#Div<uint256>».div.signature
    Sol.Std.std.Div.signature Sol.Std.std.«impl#Div<uint256>».div.definition 0

private theorem modFrame : FrameAdmitted std (UintMod.body std).context (UintMod.body std).source :=
  std_method_frame Sol.Std.std.«impl#Mod<uint256>».signature Sol.Std.std.«impl#Mod<uint256>».mod.signature
    Sol.Std.std.Mod.signature Sol.Std.std.«impl#Mod<uint256>».mod.definition 0

/-- When `a * b` fits in 256 bits, every run of `uint256`'s `*` returns the product and leaves
the state as it was. -/
theorem uintMul_every (a b : Word) (s : Evm.State) (ok : MulFits a b Word.maximum) :
    EntryReturns std (UintMul.body std) [] [uintValue a, uintValue b] s (uintValue (a.mul b)) s :=
  Returns.atEntry catalog mulFrame rfl (uintMul_returns (.refl _) a b s ok)

/-- When `a * b` does not fit, every run of `uint256`'s `*` reverts with `Panic(0x11)`. -/
theorem uintMul_overflow_every (a b : Word) (s : Evm.State) (over : ¬ MulFits a b Word.maximum) :
    EntryRevertsExact std (UintMul.body std) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) :=
  Reverts.atEntryExact catalog mulFrame rfl (uintMul_reverts (.refl _) a b s over)

/-- When `b ≠ 0`, every run of `uint256`'s `/` returns `a / b`, rounded down, and leaves the
state. -/
theorem uintDiv_every (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    EntryReturns std (UintDiv.body std) [] [uintValue a, uintValue b] s (uintValue (a.udiv b)) s :=
  Returns.atEntry catalog divFrame rfl (uintDiv_returns (.refl _) a b s nonzero)

/-- When `b = 0`, every run of `uint256`'s `/` reverts with `Panic(0x12)`. -/
theorem uintDiv_zero_every (a b : Word) (s : Evm.State) (zero : b = Word.zero) :
    EntryRevertsExact std (UintDiv.body std) [] [uintValue a, uintValue b] s (panicBytes divisionCode) :=
  Reverts.atEntryExact catalog divFrame rfl (uintDiv_reverts (.refl _) a b s zero)

/-- When `b ≠ 0`, every run of `uint256`'s `%` returns `a % b` and leaves the state. -/
theorem uintMod_every (a b : Word) (s : Evm.State) (nonzero : b ≠ Word.zero) :
    EntryReturns std (UintMod.body std) [] [uintValue a, uintValue b] s (uintValue (a.umod b)) s :=
  Returns.atEntry catalog modFrame rfl (uintMod_returns (.refl _) a b s nonzero)

/-- When `b = 0`, every run of `uint256`'s `%` reverts with `Panic(0x12)`. -/
theorem uintMod_zero_every (a b : Word) (s : Evm.State) (zero : b = Word.zero) :
    EntryRevertsExact std (UintMod.body std) [] [uintValue a, uintValue b] s (panicBytes divisionCode) :=
  Reverts.atEntryExact catalog modFrame rfl (uintMod_reverts (.refl _) a b s zero)

end Solcore.Prove.StdLaws
