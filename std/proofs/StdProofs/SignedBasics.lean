import StdProofs.MulDiv

/-! Signed words: `signedInt`, the integer a word holds in two's complement (`BitVec.toInt`); the
opcode wrappers `sdiv`, `smod`, `slt`, `sgt` and `sar`; std's checked signed arithmetic
`sAddChecked`, `sSubChecked`, `sMulChecked`, `sDivChecked` and `sModChecked` at any bounds; and
`int256`'s constructor and `Typedef`. A checked sum or difference fits when the integers' result
lies within the bounds (`SAddFits`, `SSubFits`); a product when `sMulChecked`'s own test passes
(`SMulFits`); a quotient unless it is the bound divided by `-1` (`SDivFits`). -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.opcodes.sdiv.definition as SDivOp
solcore_prepare Sol.Std.opcodes.smod.definition as SModOp
solcore_prepare Sol.Std.opcodes.slt.definition as SltOp
solcore_prepare Sol.Std.opcodes.sgt.definition as SgtOp
solcore_prepare Sol.Std.opcodes.sar.definition as SarOp
solcore_prepare Sol.Std.std.sAddChecked.definition as SAddChecked
solcore_prepare Sol.Std.std.sSubChecked.definition as SSubChecked
solcore_prepare Sol.Std.std.sMulChecked.definition as SMulChecked
solcore_prepare Sol.Std.std.sDivChecked.definition as SDivChecked
solcore_prepare Sol.Std.std.sModChecked.definition as SModChecked

/-- The integer a word holds in two's complement: the word as a 256-bit vector, read as a signed
integer. -/
def signedInt (w : Word) : Int := (BitVec.ofNat 256 w.val).toInt

/-- The two cases of `signedInt`: the word's value below `2^255`, else its value minus `2^256`. -/
theorem signedInt_spec (w : Word) :
    (w.val < 2 ^ 255 ∧ signedInt w = w.val) ∨
      (2 ^ 255 ≤ w.val ∧ w.val < 2 ^ 256 ∧ signedInt w = (w.val : Int) - 2 ^ 256) := by
  have hw := w.isLt
  simp only [Core.wordModulus] at hw
  rw [signedInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  split <;> omega

/-- The EVM's signed comparison compares the integers the words hold. -/
theorem signedGt_eq (a b : Word) : a.signedGt b = decide (signedInt b < signedInt a) := by
  unfold Word.signedGt
  have ha := signedInt_spec a; have hb := signedInt_spec b
  split <;> split <;> simp [Fin.lt_def] <;> omega

/-- `and` of two flags is the flag of both. -/
@[solcore_eval] theorem and_flags (a b : Bool) :
    (flagWord a).bitAnd (flagWord b) = flagWord (a && b) := by cases a <;> cases b <;> rfl

@[solcore_eval] theorem signedInt_zero : signedInt Word.zero = 0 := by decide

/-- `iszero` gives `decide (v = 0)`'s flag. -/
theorem iszero_flagWord (v : Word) (s : Evm.State) :
    Evm.iszero v s = flagWord (decide (v = Word.zero)) := by
  change flagWord (v == Word.zero) = _
  rw [Bool.beq_eq_decide_eq]

/-- The integers `a` and `b` hold add to one within `lo` and `hi`. -/
abbrev SAddFits (a b lo hi : Word) : Prop :=
  signedInt lo ≤ signedInt a + signedInt b ∧ signedInt a + signedInt b ≤ signedInt hi

/-- The integer `b` holds, taken from the one `a` holds, gives one within `lo` and `hi`. -/
abbrev SSubFits (a b lo hi : Word) : Prop :=
  signedInt lo ≤ signedInt a - signedInt b ∧ signedInt a - signedInt b ≤ signedInt hi

/-- `sMulChecked`'s test: `a` is zero, or the wrapped product lies within `lo` and `hi`, its
signed division by `a` gives `b` back, and the product is not `-1` times `lo`. -/
abbrev SMulFits (a b lo hi : Word) : Prop :=
  a = Word.zero ∨ (signedInt lo ≤ signedInt (a.mul b) ∧ signedInt (a.mul b) ≤ signedInt hi ∧
    (a.mul b).sdiv a = b ∧ ¬ (a = Word.maximum ∧ b = lo))

/-- The signed quotient is not the one that overflows: the bound `lo` divided by `-1`. -/
def SDivFits (a b lo : Word) : Prop := ¬ (a = lo ∧ b = Word.maximum)

instance (a b lo : Word) : Decidable (SDivFits a b lo) := inferInstanceAs (Decidable (¬ _))

/-- A signed division's outcome: `Panic(0x12)` for a zero divisor, else as `checkedResult`. -/
def sdivResult (nonzero fits : Bool) (v : Value) : Except Stop Value :=
  if nonzero then checkedResult fits v else .error (.fault (.halted (.revert (panicBytes divisionCode))))
def sdivState (nonzero fits : Bool) (s : Evm.State) : Evm.State :=
  if nonzero then checkedState fits s else panicState divisionCode s

theorem sAdd_branch (a b lo hi : Word) :
    ((decide (signedInt (a.add b) < signedInt lo) || decide (signedInt hi < signedInt (a.add b))) ||
      ((decide (0 < signedInt b) && decide (signedInt (a.add b) < signedInt a)) ||
        (decide (signedInt b < 0) && decide (signedInt a < signedInt (a.add b))))) =
      !decide (SAddFits a b lo hi) := by
  have hr : (a.add b).val = (a.val + b.val) % 2 ^ 256 := rfl
  have := signedInt_spec a; have := signedInt_spec b; have := signedInt_spec lo
  have := signedInt_spec hi; have := signedInt_spec (a.add b)
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, SAddFits]
  omega

theorem sSub_branch (a b lo hi : Word) :
    ((decide (signedInt (a.sub b) < signedInt lo) || decide (signedInt hi < signedInt (a.sub b))) ||
      ((decide (signedInt b < 0) && decide (signedInt (a.sub b) < signedInt a)) ||
        (decide (0 < signedInt b) && decide (signedInt a < signedInt (a.sub b))))) =
      !decide (SSubFits a b lo hi) := by
  have hr : (a.sub b).val = ((2 ^ 256 - b.val) + a.val) % 2 ^ 256 := rfl
  have := signedInt_spec a; have := signedInt_spec b; have := signedInt_spec lo
  have := signedInt_spec hi; have := signedInt_spec (a.sub b)
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, SSubFits]
  omega

theorem sMul_branch (a b lo hi : Word) (nonzero : ¬ a = Word.zero) :
    (decide (signedInt (a.mul b) < signedInt lo) || decide (signedInt hi < signedInt (a.mul b)) ||
      (!decide ((a.mul b).sdiv a = b) || decide (a = Word.maximum) && decide (b = lo))) =
      !decide (SMulFits a b lo hi) := by
  unfold SMulFits
  simp only [nonzero, false_or, Bool.decide_and, decide_not]
  generalize decide ((a.mul b).sdiv a = b) = d1
  generalize decide (a = Word.maximum) = d2
  generalize decide (b = lo) = d3
  generalize signedInt (a.mul b) = r
  generalize signedInt lo = l
  generalize signedInt hi = u
  cases d1 <;> cases d2 <;> cases d3 <;> simp <;> (rw [Bool.eq_iff_iff]; simp <;> omega)

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sdiv_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SDivOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.sdiv b))) h.evm := by
  solcore_opcode SDivOp at 0 [Evm.sdiv]

@[solcore_law] theorem smod_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SModOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.smod b))) h.evm := by
  solcore_opcode SModOp at 0 [Evm.smod]

@[solcore_law] theorem sar_op (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p SarOp.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftArithmeticRight n))) h.evm := by
  solcore_opcode SarOp at 0 [Evm.sar]

@[solcore_law] theorem sgt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SgtOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (signedInt b < signedInt a))))) h.evm := by
  rw [← signedGt_eq]
  solcore_opcode SgtOp at 0

@[solcore_law] theorem slt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SltOp.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (signedInt a < signedInt b))))) h.evm := by
  rw [← signedGt_eq]
  solcore_opcode SltOp at 0

@[solcore_law] theorem sAddChecked_law (a b lo hi : Word) (h : Heap) :
    let fits := decide (SAddFits a b lo hi)
    CallOutcome (applyFunction p SAddChecked.instantiation [] [.word a, .word b, .word lo, .word hi]) h
      (checkedResult fits (.word (a.add b))) (checkedState fits h.evm) := by
  dsimp only
  by_cases ok : SAddFits a b lo hi <;>
    solcore_run SAddChecked [sAdd_branch, ok, checkedResult, checkedState, arithmeticCode]

@[solcore_law] theorem sSubChecked_law (a b lo hi : Word) (h : Heap) :
    let fits := decide (SSubFits a b lo hi)
    CallOutcome (applyFunction p SSubChecked.instantiation [] [.word a, .word b, .word lo, .word hi]) h
      (checkedResult fits (.word (a.sub b))) (checkedState fits h.evm) := by
  dsimp only
  by_cases ok : SSubFits a b lo hi <;>
    solcore_run SSubChecked [sSub_branch, ok, checkedResult, checkedState, arithmeticCode]

@[solcore_law] theorem sModChecked_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p SModChecked.instantiation [] [.word a, .word b]) h
      (divCheckedResult (decide (b ≠ Word.zero)) (.word (a.smod b)))
      (divCheckedState (decide (b ≠ Word.zero)) h.evm) := by
  by_cases zero : b = Word.zero <;>
    solcore_run SModChecked [iszero_flagWord, zero, divCheckedResult, divCheckedState, divisionCode]

@[solcore_law] theorem sDivChecked_law (a b lo : Word) (h : Heap) :
    CallOutcome (applyFunction p SDivChecked.instantiation [] [.word a, .word b, .word lo]) h
      (sdivResult (decide (b ≠ Word.zero)) (decide (SDivFits a b lo)) (.word (a.sdiv b)))
      (sdivState (decide (b ≠ Word.zero)) (decide (SDivFits a b lo)) h.evm) := by
  by_cases zero : b = Word.zero
  · solcore_run SDivChecked [iszero_flagWord, zero, sdivResult, sdivState, divisionCode]
  · have branch : (decide (a = lo) && decide (b = Word.maximum)) = !decide (SDivFits a b lo) := by
      show _ = !decide (¬ (a = lo ∧ b = Word.maximum))
      rw [decide_not, Bool.not_not, Bool.decide_and]
    cases d : decide (SDivFits a b lo) <;>
      solcore_run SDivChecked [iszero_flagWord, zero, branch, d, sdivResult, sdivState, checkedResult,
        checkedState, arithmeticCode]

@[solcore_law] theorem sMulChecked_law (a b lo hi : Word) (h : Heap) :
    let fits := decide (SMulFits a b lo hi)
    CallOutcome (applyFunction p SMulChecked.instantiation [] [.word a, .word b, .word lo, .word hi]) h
      (checkedResult fits (.word (a.mul b))) (checkedState fits h.evm) := by
  dsimp only
  by_cases zero : a = Word.zero
  · subst zero
    have product : Word.zero.mul b = Word.zero := Fin.ext (by simp [Word.mul, Fin.val_mul, Word.zero])
    have fits : SMulFits Word.zero b lo hi := Or.inl rfl
    solcore_run SMulChecked [iszero_flagWord, product, fits, checkedResult, checkedState]
  · by_cases ok : SMulFits a b lo hi <;>
      solcore_run SMulChecked [iszero_flagWord, zero, sMul_branch a b lo hi zero, ok, checkedResult,
        checkedState, arithmeticCode]
end

/-! `int256`, a word with no check: its constructor, `Typedef.abs` and `Typedef.rep`. -/

solcore_data int256Value : Word → Value := wrapped Sol.Std.signed.int256.id
solcore_prepare Sol.Std.signed.int256.function.definition as I256Of
solcore_word_rep Sol.Std.signed.«impl#Typedef<int256,word>» as RepInt256 using int256Value
solcore_prepare Sol.Std.signed.«impl#Typedef<int256,word>».abs.definition as Int256Abs

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `int256(w)` checks nothing: every word is an `int256`. -/
@[solcore_law] theorem i256Of_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p I256Of.instantiation [] [.word w]) h (.ok (int256Value w)) h.evm := by
  solcore_run I256Of [int256Value, wrapped]

@[solcore_law] theorem int256Abs_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (Int256Abs.body p) [] [.word w]) h (.ok (int256Value w)) h.evm := by
  solcore_run Int256Abs
end

end Solcore.Prove.StdLaws
