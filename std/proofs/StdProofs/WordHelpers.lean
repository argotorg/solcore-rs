import StdProofs.Basics
import StdProofs.Instances
import StdProofs.Conversion
import StdProofs.Events
import StdProofs.Reps
import StdProofs.Opcodes
import Solcore.Prove.Project.Entry.Prepare

/-! std's word helpers, in three parts:

- the panics: `unimplemented`, `out_of_bounds`, and `absurd` at a type (`solcore_absurd`);
- the word operators: the helpers `borWord` to `mulWord` and their operators at `word`; `&`, `|`,
  `^` and `minVal` at `uint256`; and `Num`'s `fromWord`, `sub` and `gt` at `uint256`;
- the commands for a type that a project names: `<<` and `>>` at `word` and `uint256` by a
  shift-amount type (`solcore_shifts_by`), and `toWord` at a one-word type (`solcore_to_word`). -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command StdTypes
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Project.Entry (field)

set_option quotPrecheck false
local notation "B4" => TypeSystem.Ty.nominal Sol.Std.std.bytes4.id []
local notation "eqUint" => implEvidence Sol.Std.std.«impl#Eq<uint256>».signature [] []
local notation "ordUint" => implEvidence Sol.Std.std.«impl#Ord<uint256>».signature [] [eqUint]
local notation "numSupers" => [implEvidence Sol.Std.std.«impl#Add<uint256>».signature [] [],
  implEvidence Sol.Std.std.«impl#Sub<uint256>».signature [] [],
  implEvidence Sol.Std.std.«impl#Bounded<uint256>».signature [] [], eqUint, ordUint,
  implEvidence Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []]
local notation "amountWord" => implEvidence Sol.Std.std.«impl#ShiftAmount<word>».signature [] []
local notation "amountUint" => implEvidence Sol.Std.std.«impl#ShiftAmount<uint256>».signature [] []

/-! ### The panics -/

solcore_prepare Sol.Std.std.unimplemented.definition as Unimplemented
solcore_prepare Sol.Std.std.out_of_bounds.definition as OutOfBounds

/-- `Unimplemented()`, the error `unimplemented` reverts with. -/
def unimplementedError : Word := Word.ofNatModulo 0x6e128399
/-- Solidity's panic code for an index or slice bound outside an array. -/
def boundsCode : Word := Word.ofNatModulo 0x32

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `unimplemented()` reverts with `Unimplemented()`'s four bytes. -/
@[solcore_law] theorem unimplemented_law (h : Heap) :
    CallOutcome (applyFunction p Unimplemented.instantiation [] []) h
      (.error (.fault (.halted (.revert (errorBytes unimplementedError))))) (errorState unimplementedError h.evm) := by
  solcore_run Unimplemented [unimplementedError]

/-- `out_of_bounds()` reverts with `Panic(0x32)`. -/
@[solcore_law] theorem outOfBounds_law (h : Heap) :
    CallOutcome (applyFunction p OutOfBounds.instantiation [] []) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
  solcore_run OutOfBounds [boundsCode]
end

/-- `absurd()` at a type: it reverts with no data before its recursive `return`. -/
syntax "solcore_absurd " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_absurd at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    elabCommand (← `(solcore_derive Sol.Std.std.absurd.definition as $name in $base at [$ty]
      | => [] yields .error (.fault (.halted (.revert []))) leaving id))

solcore_absurd at TypeSystem.Ty.word as AbsurdWord
solcore_absurd at uintTy as AbsurdUint
solcore_absurd at addressTy as AbsurdAddress
solcore_absurd at bytes32Ty as AbsurdBytes32
solcore_absurd at TypeSystem.Ty.unit as AbsurdUnit
solcore_absurd at (TypeSystem.Ty.constructor (.builtin .bool)) as AbsurdBool

/-! ### The word operators -/

solcore_prepare Sol.Std.std.borWord.definition as BorWord
solcore_prepare Sol.Std.std.bxorWord.definition as BxorWord
solcore_prepare Sol.Std.std.bshlWord.definition as BshlWord
solcore_prepare Sol.Std.std.bshrWord.definition as BshrWord
solcore_prepare Sol.Std.std.mulWord.definition as MulWord
solcore_prepare Sol.Std.std.«impl#Mul<word>».mul.definition as WordMul
solcore_prepare Sol.Std.std.«impl#Div<word>».div.definition as WordDiv
solcore_prepare Sol.Std.std.«impl#BitOr<word>».bor.definition as WordBor
solcore_prepare Sol.Std.std.«impl#BitXor<word>».bxor.definition as WordBxor
solcore_prepare Sol.Std.std.«impl#ShiftAmount<word>».amount.definition as WordAmount
solcore_prepare Sol.Std.std.«impl#Bounded<word>».maxVal.definition as WordMax
solcore_prepare Sol.Std.std.«impl#Bounded<word>».minVal.definition as WordMin
solcore_prepare Sol.Std.std.«impl#ShiftAmount<uint256>».amount.definition as UintAmount
solcore_prepare Sol.Std.std.«impl#BitAnd<uint256>».band.definition as UintBand
solcore_prepare Sol.Std.std.«impl#BitOr<uint256>».bor.definition as UintBor
solcore_prepare Sol.Std.std.«impl#BitXor<uint256>».bxor.definition as UintBxor
solcore_prepare Sol.Std.std.«impl#Bounded<uint256>».minVal.definition as UintMin
solcore_prepare Sol.Std.std.«impl#Num<$0>».fromWord.definition as NumFromWord at [uintTy]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Num<$0>».sub.definition as NumSub at [uintTy]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.«impl#Num<$0>».gt.definition as NumGt at [uintTy]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem borWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p BorWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitOr b))) h.evm := by
  solcore_run BorWord

@[solcore_law] theorem bxorWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p BxorWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitXor b))) h.evm := by
  solcore_run BxorWord

/-- `bshlWord(n, x)` shifts `x` left by `n` bits. -/
@[solcore_law] theorem bshlWord_law (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p BshlWord.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftLeft n))) h.evm := by
  solcore_run BshlWord

/-- `bshrWord(n, x)` shifts `x` right by `n` bits. -/
@[solcore_law] theorem bshrWord_law (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p BshrWord.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftRight n))) h.evm := by
  solcore_run BshrWord

@[solcore_law] theorem mulWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p MulWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.mul b))) h.evm := by
  solcore_run MulWord

@[solcore_law] theorem wordMul_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordMul.body p) [] [.word a, .word b]) h (.ok (.word (a.mul b))) h.evm := by
  solcore_run WordMul

/-- `/` at `word` is the EVM's `div`: 0 for a zero divisor. -/
@[solcore_law] theorem wordDiv_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordDiv.body p) [] [.word a, .word b]) h (.ok (.word (a.udiv b))) h.evm := by
  solcore_run WordDiv

@[solcore_law] theorem wordBor_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordBor.body p) [] [.word a, .word b]) h (.ok (.word (a.bitOr b))) h.evm := by
  solcore_run WordBor

@[solcore_law] theorem wordBxor_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordBxor.body p) [] [.word a, .word b]) h (.ok (.word (a.bitXor b))) h.evm := by
  solcore_run WordBxor

@[solcore_law] theorem wordAmount_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (WordAmount.body p) [] [.word x]) h (.ok (.word x)) h.evm := by
  solcore_run WordAmount

@[solcore_law] theorem wordMax_law (h : Heap) :
    CallOutcome (invokeBody p (WordMax.body p) [] []) h (.ok (.word Word.maximum)) h.evm := by
  solcore_run WordMax
  exact ⟨rfl, [], by simp⟩

@[solcore_law] theorem wordMin_law (h : Heap) :
    CallOutcome (invokeBody p (WordMin.body p) [] []) h (.ok (.word Word.zero)) h.evm := by
  solcore_run WordMin
  exact ⟨[], by simp⟩

@[solcore_law] theorem uintAmount_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintAmount.body p) [] [uintValue x]) h (.ok (.word x)) h.evm := by
  solcore_run UintAmount

@[solcore_law] theorem uintBand_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintBand.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.bitAnd b))) h.evm := by
  solcore_run UintBand

@[solcore_law] theorem uintBor_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintBor.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.bitOr b))) h.evm := by
  solcore_run UintBor

@[solcore_law] theorem uintBxor_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (UintBxor.body p) [] [uintValue a, uintValue b]) h
      (.ok (uintValue (a.bitXor b))) h.evm := by
  solcore_run UintBxor

@[solcore_law] theorem uintMin_law (h : Heap) :
    CallOutcome (invokeBody p (UintMin.body p) [] []) h (.ok (uintValue Word.zero)) h.evm := by
  solcore_run UintMin
  exact ⟨rfl, [], by simp⟩

@[solcore_law] theorem numFromWord_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumFromWord.body p) NumFromWord.evidence [.word x]) h (.ok (uintValue x)) h.evm := by
  solcore_run NumFromWord

@[solcore_law] theorem numSub_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumSub.body p) NumSub.evidence [uintValue a, uintValue b]) h
      (checkedResult (decide (SubFits a b)) (uintValue (a.sub b))) (checkedState (decide (SubFits a b)) h.evm) := by
  by_cases ok : SubFits a b <;> solcore_run NumSub [checkedResult, checkedState, ok]

@[solcore_law] theorem numGt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumGt.body p) NumGt.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run NumGt
end

/-! ### The commands -/

/-- Prove `<<` and `>>` at `word` and at `uint256` by one shift-amount type `ty`: `amount` is
its `ShiftAmount` evidence, and its value `encode n` gives the amount `n` through its registered
`ShiftAmount.amount` law. The laws are `<name>.WordShl.law`, `WordShr`, `UintShl` and `UintShr`;
the `uint256` ones run the `word` ones. -/
syntax "solcore_shifts_by " term:max term:max term:max " as " ident : command

elab_rules : command
  | `(solcore_shifts_by $ty $amount $encode as $name) => do
    let ty ← typeSyntax ty
    let shifts : List (Name × Name × Name × Bool) :=
      [(`WordShl, `Sol.Std.std.«impl#Shl<word,$0>».bshl.definition, ``Word.shiftLeft, false),
       (`WordShr, `Sol.Std.std.«impl#Shr<word,$0>».bshr.definition, ``Word.shiftRight, false),
       (`UintShl, `Sol.Std.std.«impl#Shl<uint256,$0>».bshl.definition, ``Word.shiftLeft, true),
       (`UintShr, `Sol.Std.std.«impl#Shr<uint256,$0>».bshr.definition, ``Word.shiftRight, true)]
    for (label, method, op, uint) in shifts do
      let prep := field name label
      elabCommand (← `(solcore_prepare $(mkIdent method) as $prep at [$ty] with evidenceDictionary [$amount]))
      let enc ← if uint then `(uintValue) else `(Value.word)
      elabCommand (← `(@[solcore_law] theorem $(field prep `law) {p : Program} (ext : Sol.Std.program.Extends p)
          (x n : Word) (h : Heap) :
          CallOutcome (invokeBody p ($(field prep `body) p) $(field prep `evidence) [$enc x, $encode n]) h
            (.ok ($enc ($(mkIdent op) x n))) h.evm := by
        solcore_run $prep:ident))

solcore_shifts_by TypeSystem.Ty.word amountWord Value.word as ShiftByWord
solcore_shifts_by uintTy amountUint uintValue as ShiftByUint

/-- `toWord(x)` at a one-word type: its `Typedef<word>` evidence `rep` and its value `encode w`. -/
syntax "solcore_to_word " "at " term " using " term:max term:max " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_to_word at $ty using $rep $encode as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    elabCommand (← `(solcore_derive Sol.Std.std.toWord.definition as $name in $base at [$ty]
      with evidenceDictionary [$rep] | (w : Word) => [$encode w] yields .ok (.word w) leaving id))

solcore_to_word at uintTy using RepUint.member uintValue as ToWordUint
solcore_to_word at addressTy using RepAddress.member addressValue as ToWordAddress
solcore_to_word at bytes32Ty using RepBytes32.member RepBytes32.encode as ToWordBytes32
solcore_to_word at B4 using RepBytes4.member RepBytes4.encode as ToWordBytes4

end Solcore.Prove.StdLaws
