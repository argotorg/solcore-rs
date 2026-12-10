import StdProofs.Scalar
import StdProofs.Pure

/-! Comparison: the flag an EVM comparison gives and the wrapper laws in that form (`eq_op` to
`sub_op`); `==`, `!=`, `>`, `>=`, `<=` at `word`, `uint256` and `address`, and `<` at `uint256`;
`maxWord`, `minWord`; and `frombool`, which writes a flag. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "Addr" => TypeSystem.Ty.nominal Sol.Std.std.address.id []
local notation "eqUint" => discharge Sol.Std.std.«impl#Eq<uint256>».signature [] []
local notation "ordUint" => discharge Sol.Std.std.«impl#Ord<uint256>».signature [] [eqUint]
local notation "eqWord" => discharge Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "eqAddress" => discharge Sol.Std.std.«impl#Eq<address>».signature [] []

solcore_prepare Sol.Std.std.ge.definition as Ge at [Uint]
  with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.le.definition as Le at [Uint]
  with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.lt.definition as LtUint at [Uint]
  with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.«impl#Ord<uint256>».gt.definition as UintGt
  with evidenceDictionary [eqUint, eqUint]
solcore_prepare Sol.Std.std.«impl#Ord<word>».gt.definition as WordGt
  with evidenceDictionary [eqWord, eqWord]
solcore_prepare Sol.Std.std.gtWord.definition as GtWord
solcore_prepare Sol.Std.std.ne.definition as NeAddress at [Addr]
  with evidenceDictionary [eqAddress]
solcore_prepare Sol.Std.std.«impl#Eq<address>».eq.definition as AddressEq
solcore_prepare Sol.Std.std.«impl#Eq<word>».eq.definition as WordEq
solcore_prepare Sol.Std.std.eqWord.definition as EqWord
solcore_prepare Sol.Std.std.ne.definition as NeUint at [Uint]
  with evidenceDictionary [eqUint]
solcore_prepare Sol.Std.std.«impl#Eq<uint256>».eq.definition as UintEq
solcore_prepare Sol.Std.std.ne.definition as NeWord at [.word] with evidenceDictionary [eqWord]
solcore_prepare Sol.Std.std.maxWord.definition as MaxWord
solcore_prepare Sol.Std.std.minWord.definition as MinWord
solcore_prepare Sol.Std.std.frombool.definition as FromBool

def flagWord (b : Bool) : Word := if b then Word.ofNatModulo 1 else Word.zero

@[solcore_eval] theorem toBool_flag (b : Bool) : decide (flagWord b ≠ Word.zero) = b := by
  cases b <;> decide

@[solcore_eval] theorem flag_eq_zero (b : Bool) : decide (flagWord b = Word.zero) = !b := by
  cases b <;> decide

@[solcore_eval] theorem or_flags (a b : Bool) :
    (flagWord a).bitOr (flagWord b) = flagWord (a || b) := by cases a <;> cases b <;> rfl

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem eq_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Eq.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a = b))))) h.evm := by
  have run := OpcodeLaw.eq ext a b h
  change CallOutcome (applyFunction p Eq.instantiation [] [.word a, .word b]) h
    (.ok (.word (flagWord (a == b)))) h.evm at run
  simpa only [Bool.beq_eq_decide_eq] using run

@[solcore_law] theorem gt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Gt.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a > b))))) h.evm := OpcodeLaw.gt ext a b h

@[solcore_law] theorem or_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Or.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitOr b))) h.evm := OpcodeLaw.bitOr ext a b h

@[solcore_law] theorem not_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p Not.instantiation [] [.word a]) h
      (.ok (.word a.bitNot)) h.evm := OpcodeLaw.bitNot ext a h

@[solcore_law] theorem shl_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Shl.instantiation [] [.word a, .word b]) h
      (.ok (.word (b.shiftLeft a))) h.evm := OpcodeLaw.shl ext a b h

@[solcore_law] theorem sub_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Sub.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.sub b))) h.evm := OpcodeLaw.sub ext a b h

@[solcore_law] theorem eqWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p EqWord.instantiation [] [.word a, .word b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run EqWord

@[solcore_law] theorem wordEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordEq.body p) [] [.word a, .word b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run WordEq

@[solcore_law] theorem uintEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintEq.body p) [] [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run UintEq

@[solcore_law] theorem addressEq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (AddressEq.body p) [] [addressValue a, addressValue b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run AddressEq

@[solcore_law] theorem gtWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p GtWord.instantiation [] [.word a, .word b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run GtWord

@[solcore_law] theorem wordGt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordGt.body p) WordGt.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run WordGt

@[solcore_law] theorem uintGt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintGt.body p) UintGt.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run UintGt

@[solcore_law] theorem le_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Le.instantiation Le.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≤ b)))) h.evm := by
  solcore_run Le <;> simp [← decide_not, Fin.not_le]

@[solcore_law] theorem ge_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Ge.instantiation Ge.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≥ b)))) h.evm := by
  solcore_run Ge

@[solcore_law] theorem ltUint_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p LtUint.instantiation LtUint.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a < b)))) h.evm := by
  solcore_run LtUint

@[solcore_law] theorem neUint_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p NeUint.instantiation NeUint.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a ≠ b)))) h.evm := by
  solcore_run NeUint

@[solcore_law] theorem neAddress_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p NeAddress.instantiation NeAddress.evidence [addressValue a, addressValue b]) h
      (.ok (.bool (decide (a ≠ b)))) h.evm := by
  solcore_run NeAddress


@[solcore_law] theorem neWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p NeWord.instantiation NeWord.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a ≠ b)))) h.evm := by
  solcore_run NeWord

@[solcore_law] theorem maxWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p MaxWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (if a > b then a else b))) h.evm := by
  by_cases gt : a > b <;> solcore_run MaxWord [gt]

@[solcore_law] theorem minWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p MinWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (if a > b then b else a))) h.evm := by
  by_cases gt : a > b <;> solcore_run MinWord [gt]

@[solcore_law] theorem frombool_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p FromBool.instantiation [] [.bool b]) h (.ok (.word (flagWord b))) h.evm := by
  cases b <;> solcore_run FromBool [flagWord]

theorem maxWord_returns (a b : Word) (s : Evm.State) :
    Returns p (MaxWord.body p) [] [.word a, .word b] s (.word (if a > b then a else b)) s := by
  solcore_result MaxWord

theorem minWord_returns (a b : Word) (s : Evm.State) :
    Returns p (MinWord.body p) [] [.word a, .word b] s (.word (if a > b then b else a)) s := by
  solcore_result MinWord

theorem frombool_returns (b : Bool) (s : Evm.State) :
    Returns p (FromBool.body p) [] [.bool b] s (.word (flagWord b)) s := by
  solcore_result FromBool

end

open Determinism in
local instance comparisonAdmission : FormAdmission := .withFaults
open Determinism
local notation "std" => Sol.Std.program

/-- Every run of `maxWord(a, b)` returns the larger word, unsigned, and leaves the state. -/
theorem maxWord_every (a b : Word) (s : Evm.State) :
    EntryReturns std (MaxWord.body std) [] [.word a, .word b] s (.word (if a > b then a else b)) s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame MaxWord) rfl (maxWord_returns (.refl _) a b s)

/-- Every run of `minWord(a, b)` returns the smaller word, unsigned, and leaves the state. -/
theorem minWord_every (a b : Word) (s : Evm.State) :
    EntryReturns std (MinWord.body std) [] [.word a, .word b] s (.word (if a > b then b else a)) s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame MinWord) rfl (minWord_returns (.refl _) a b s)

/-- Every run of `frombool(b)` returns 1 for `true` and 0 for `false`. -/
theorem frombool_every (b : Bool) (s : Evm.State) :
    EntryReturns std (FromBool.body std) [] [.bool b] s (.word (flagWord b)) s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame FromBool) rfl (frombool_returns (.refl _) b s)

end Solcore.Prove.StdLaws
