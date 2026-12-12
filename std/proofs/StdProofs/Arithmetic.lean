import StdProofs.Panic

/-! Checked arithmetic: `uAddChecked`, `uSubChecked`, `uint256`'s `Typedef` round trip, `+`, `-`,
`maxVal` (also through `Num`); the bound `AddFits` and the outcome `checkedResult` of a checked
operation, which reverts with `Panic(0x11)`. The other widths' arithmetic is `Unsigned`'s and
`Signed`'s. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "addUint" => discharge Sol.Std.std.«impl#Add<uint256>».signature [] []
local notation "subUint" => discharge Sol.Std.std.«impl#Sub<uint256>».signature [] []
local notation "boundedUint" => discharge Sol.Std.std.«impl#Bounded<uint256>».signature [] []
local notation "eqUint" => discharge Sol.Std.std.«impl#Eq<uint256>».signature [] []
local notation "ordUint" => discharge Sol.Std.std.«impl#Ord<uint256>».signature [] [eqUint]
local notation "typedefUint" => discharge Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []
-- Dispatch supplies the trait superclasses, the written impl premises and their superclass evidence.
local notation "numSupers" => [addUint, subUint, boundedUint, eqUint, ordUint, typedefUint]

solcore_prepare Sol.Std.std.«impl#Num<$0>».add.definition as NumAdd at [Uint]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Add<uint256>».add.definition as UintAdd
solcore_prepare Sol.Std.std.«impl#Typedef<uint256,word>».abs.definition as UintAbs
solcore_prepare Sol.Std.std.uAddChecked.definition as CheckedAdd
solcore_prepare Sol.Std.std.«impl#Num<$0>».maxVal.definition as NumMax at [Uint]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Bounded<uint256>».maxVal.definition as UintMax
solcore_prepare Sol.Std.std.«impl#Sub<uint256>».sub.definition as UintSub
solcore_prepare Sol.Std.std.uSubChecked.definition as CheckedSub

/-- The unsigned wrapped sum is at least its first addend exactly when addition fits. -/
abbrev AddFits (a b : Word) : Prop := a ≤ a.add b
/-- The unsigned difference does not go below zero. -/
abbrev SubFits (a b : Word) : Prop := b ≤ a

theorem addFits_iff (a b : Word) : AddFits a b ↔ a.val + b.val < Core.wordModulus := by
  change a.val ≤ (a.val + b.val) % Core.wordModulus ↔ _
  by_cases fits : a.val + b.val < Core.wordModulus
  · simp [Nat.mod_eq_of_lt fits, fits]
  · have ha := a.isLt
    have hb := b.isLt
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt fits), Nat.mod_eq_of_lt (by omega)]
    omega

def arithmeticCode := Word.ofNatModulo 17
def checkedResult (fits : Bool) (v : Value) : Except Stop Value :=
  if fits then .ok v else .error (.fault (.halted (.revert (panicBytes arithmeticCode))))
def checkedState (fits : Bool) (s : Evm.State) : Evm.State :=
  if fits then s else panicState arithmeticCode s

@[solcore_eval] theorem atMostMax (x : Word) : x ≤ Word.maximum := by
  have hx := x.isLt
  change x.val ≤ Core.wordModulus - 1
  omega

@[solcore_eval] theorem not_zero : Word.zero.bitNot = Word.maximum := rfl

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem uintAbs_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAbs.body p) [] [.word x]) h (.ok (uintValue x)) h.evm := by
  solcore_run UintAbs [wrapped]

@[solcore_law] theorem uintMax_law (h : Heap) :
    CallOutcome (invokeBody p (UintMax.body p) [] []) h (.ok (uintValue Word.maximum)) h.evm := by
  solcore_run UintMax [wrapped]
  exact ⟨rfl, [], by simp⟩

@[solcore_law] theorem numMax_law (h : Heap) :
    CallOutcome (invokeBody p (NumMax.body p) NumMax.evidence []) h (.ok (uintValue Word.maximum)) h.evm := by
  solcore_run NumMax

@[solcore_law] theorem checkedAdd_law (a b m : Word) (h : Heap) :
    let fits := decide (AddFits a b ∧ a.add b ≤ m)
    CallOutcome (applyFunction p CheckedAdd.instantiation [] [.word a, .word b, .word m]) h
      (checkedResult fits (.word (a.add b))) (checkedState fits h.evm) := by
  dsimp only
  have branch : ((decide (a.add b < a)) || (decide (m < a.add b))) =
      !(decide (AddFits a b ∧ a.add b ≤ m)) := by
    simp [AddFits, Bool.not_and, ← decide_not, Fin.not_le]
  by_cases ok : AddFits a b ∧ a.add b ≤ m <;>
    solcore_run CheckedAdd [branch, ok, checkedResult, checkedState, arithmeticCode]

@[solcore_law] theorem checkedSub_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p CheckedSub.instantiation [] [.word a, .word b]) h
      (checkedResult (decide (SubFits a b)) (.word (a.sub b))) (checkedState (decide (SubFits a b)) h.evm) := by
  by_cases low : a < b <;>
    solcore_run CheckedSub [low, SubFits, checkedResult, checkedState, arithmeticCode,
      show (b ≤ a) ↔ ¬ (a < b) from Iff.symm Fin.not_lt]

@[solcore_law] theorem uintAdd_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAdd.body p) [] [uintValue a, uintValue b]) h
      (checkedResult (decide (AddFits a b)) (uintValue (a.add b))) (checkedState (decide (AddFits a b)) h.evm) := by
  by_cases ok : AddFits a b <;>
    solcore_run UintAdd [checkedResult, checkedState, ok]

@[solcore_law] theorem numAdd_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumAdd.body p) NumAdd.evidence [uintValue a, uintValue b]) h
      (checkedResult (decide (AddFits a b)) (uintValue (a.add b))) (checkedState (decide (AddFits a b)) h.evm) := by
  by_cases ok : AddFits a b <;> solcore_run NumAdd [checkedResult, checkedState, ok]

@[solcore_law] theorem uintSub_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintSub.body p) [] [uintValue a, uintValue b]) h
      (checkedResult (decide (SubFits a b)) (uintValue (a.sub b))) (checkedState (decide (SubFits a b)) h.evm) := by
  by_cases ok : SubFits a b <;> solcore_run UintSub [checkedResult, checkedState, ok]

theorem uintAdd_returns (a b : Word) (s : Evm.State) (ok : AddFits a b) :
    Returns p (UintAdd.body p) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s := by
  solcore_result UintAdd [checkedResult, checkedState, ok]

theorem uintAdd_reverts (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    Reverts p (UintAdd.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  solcore_result UintAdd [checkedResult, checkedState, over]

theorem uintSub_returns (a b : Word) (s : Evm.State) (ok : SubFits a b) :
    Returns p (UintSub.body p) [] [uintValue a, uintValue b] s (uintValue (a.sub b)) s := by
  solcore_result UintSub [checkedResult, checkedState, ok]

theorem uintSub_reverts (a b : Word) (s : Evm.State) (under : ¬ SubFits a b) :
    Reverts p (UintSub.body p) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) := by
  solcore_result UintSub [checkedResult, checkedState, under]

theorem uintRep_returns (x : Word) (s : Evm.State) :
    Returns p (RepUint.body p) [] [uintValue x] s (.word x) s := by
  solcore_result RepUint

theorem uintAbs_returns (x : Word) (s : Evm.State) :
    Returns p (UintAbs.body p) [] [.word x] s (uintValue x) s := by
  solcore_result UintAbs
end

open Determinism in
local instance arithmeticAdmission : FormAdmission := .withFaults
open Determinism
local notation "std" => Sol.Std.program
private abbrev catalog := Sol.Std.faultCatalog

private theorem addFrame : FrameAdmitted std (UintAdd.body std).context (UintAdd.body std).source :=
  std_method_frame Sol.Std.std.«impl#Add<uint256>».signature Sol.Std.std.«impl#Add<uint256>».add.signature
    Sol.Std.std.Add.signature Sol.Std.std.«impl#Add<uint256>».add.definition 0

private theorem subFrame : FrameAdmitted std (UintSub.body std).context (UintSub.body std).source :=
  std_method_frame Sol.Std.std.«impl#Sub<uint256>».signature Sol.Std.std.«impl#Sub<uint256>».sub.signature
    Sol.Std.std.Sub.signature Sol.Std.std.«impl#Sub<uint256>».sub.definition 0

private theorem repFrame : FrameAdmitted std (RepUint.body std).context (RepUint.body std).source :=
  std_method_frame Sol.Std.std.«impl#Typedef<uint256,word>».signature
    Sol.Std.std.«impl#Typedef<uint256,word>».rep.signature Sol.Std.std.Typedef.signature
    Sol.Std.std.«impl#Typedef<uint256,word>».rep.definition 1

private theorem absFrame : FrameAdmitted std (UintAbs.body std).context (UintAbs.body std).source :=
  std_method_frame Sol.Std.std.«impl#Typedef<uint256,word>».signature
    Sol.Std.std.«impl#Typedef<uint256,word>».abs.signature Sol.Std.std.Typedef.signature
    Sol.Std.std.«impl#Typedef<uint256,word>».abs.definition 0

/-- When `a + b` fits in 256 bits, every run of `uint256`'s `+` returns the sum and leaves
the state as it was. -/
theorem uintAdd_every (a b : Word) (s : Evm.State) (ok : AddFits a b) :
    EntryReturns std (UintAdd.body std) [] [uintValue a, uintValue b] s (uintValue (a.add b)) s :=
  Returns.atEntry catalog addFrame rfl (uintAdd_returns (.refl _) a b s ok)

/-- When `a + b` does not fit, every run of `uint256`'s `+` reverts with `Panic(0x11)`. -/
theorem uintAdd_overflow_every (a b : Word) (s : Evm.State) (over : ¬ AddFits a b) :
    EntryRevertsExact std (UintAdd.body std) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) :=
  Reverts.atEntryExact catalog addFrame rfl (uintAdd_reverts (.refl _) a b s over)

/-- When `b ≤ a`, every run of `uint256`'s `-` returns `a - b` and leaves the state. -/
theorem uintSub_every (a b : Word) (s : Evm.State) (ok : SubFits a b) :
    EntryReturns std (UintSub.body std) [] [uintValue a, uintValue b] s (uintValue (a.sub b)) s :=
  Returns.atEntry catalog subFrame rfl (uintSub_returns (.refl _) a b s ok)

/-- When `a < b`, every run of `uint256`'s `-` reverts with `Panic(0x11)`. -/
theorem uintSub_underflow_every (a b : Word) (s : Evm.State) (under : ¬ SubFits a b) :
    EntryRevertsExact std (UintSub.body std) [] [uintValue a, uintValue b] s (panicBytes arithmeticCode) :=
  Reverts.atEntryExact catalog subFrame rfl (uintSub_reverts (.refl _) a b s under)

/-- Every run of `Typedef.rep` on `uint256(x)` returns `x`. -/
theorem uintRep_every (x : Word) (s : Evm.State) :
    EntryReturns std (RepUint.body std) [] [uintValue x] s (.word x) s :=
  Returns.atEntry catalog repFrame rfl (uintRep_returns (.refl _) x s)

/-- Every run of `Typedef.abs` on a word `x` returns `uint256(x)`: with `uintRep_every`,
`rep (abs x) = x` on every run. -/
theorem uintAbs_every (x : Word) (s : Evm.State) :
    EntryReturns std (UintAbs.body std) [] [.word x] s (uintValue x) s :=
  Returns.atEntry catalog absFrame rfl (uintAbs_returns (.refl _) x s)

end Solcore.Prove.StdLaws
