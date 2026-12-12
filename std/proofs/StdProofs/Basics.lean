import StdProofs.Arithmetic
import StdProofs.Generic
import Solcore.Prove.Tactic.Trace

/-! Small bodies next to existing laws: `gt` at `uint256` and `word`, `maxVal` and `Num.toWord` at
`uint256`, `assert`, `revertEmpty`, and `fst` and `snd` at every admitted pair of types. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

local notation "Uint" => TypeSystem.Ty.nominal Sol.Std.std.uint256.id []
local notation "eqUint" => discharge Sol.Std.std.«impl#Eq<uint256>».signature [] []
local notation "ordUint" => discharge Sol.Std.std.«impl#Ord<uint256>».signature [] [eqUint]
local notation "eqWord" => discharge Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "ordWord" => discharge Sol.Std.std.«impl#Ord<word>».signature [] [eqWord]
local notation "boundedUint" => discharge Sol.Std.std.«impl#Bounded<uint256>».signature [] []
-- `Num`'s superclass evidence at `uint256`, as `Arithmetic` gives it for `NumAdd`.
local notation "numSupers" => [discharge Sol.Std.std.«impl#Add<uint256>».signature [] [],
  discharge Sol.Std.std.«impl#Sub<uint256>».signature [] [], boundedUint, eqUint, ordUint,
  discharge Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []]

solcore_prepare Sol.Std.std.gt.definition as StdGtUint at [Uint] with evidenceDictionary [ordUint, eqUint]
solcore_prepare Sol.Std.std.gt.definition as StdGtWord at [.word] with evidenceDictionary [ordWord, eqWord]
solcore_prepare Sol.Std.std.maxVal.definition as MaxValUint at [Uint] with evidenceDictionary [boundedUint]
solcore_prepare Sol.Std.std.«impl#Num<$0>».toWord.definition as NumToWord at [Uint]
  with evidenceDictionary (numSupers ++ numSupers ++ numSupers)
solcore_prepare Sol.Std.std.assert.definition as Assert
solcore_prepare Sol.Std.std.revertEmpty.definition as RevertEmpty

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem stdGtUint_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p StdGtUint.instantiation StdGtUint.evidence [uintValue a, uintValue b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run StdGtUint

@[solcore_law] theorem stdGtWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p StdGtWord.instantiation StdGtWord.evidence [.word a, .word b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run StdGtWord

@[solcore_law] theorem maxValUint_law (h : Heap) :
    CallOutcome (applyFunction p MaxValUint.instantiation MaxValUint.evidence []) h
      (.ok (uintValue Word.maximum)) h.evm := by
  solcore_run MaxValUint

@[solcore_law] theorem numToWord_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (NumToWord.body p) NumToWord.evidence [uintValue x]) h (.ok (.word x)) h.evm := by
  solcore_run NumToWord

@[solcore_law] theorem assertTrue_law (h : Heap) :
    CallOutcome (applyFunction p Assert.instantiation [] [.bool true]) h (.ok .unit) h.evm := by
  solcore_run Assert

@[solcore_law] theorem assertFalse_law (h : Heap) :
    CallOutcome (applyFunction p Assert.instantiation [] [.bool false]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  solcore_run Assert

/-- `revert(0, 0)` reads no memory, so memory does not grow. -/
@[solcore_law] theorem revertEmpty_law (h : Heap) :
    CallOutcome (applyFunction p RevertEmpty.instantiation [] []) h
      (.error (.fault (.halted (.revert [])))) h.evm := by
  have step : Evm.revert Word.zero Word.zero h.evm = .halt (.revert []) h.evm := rfl
  solcore_run RevertEmpty [OpcodeLaw.revertOp ext _ _ _ _ _ step]

theorem assert_returns (s : Evm.State) :
    Returns p (Assert.body p) [] [.bool true] s .unit s := by
  solcore_project Assert

/-- `assert(false)` halts with `INVALID` and leaves the state: no revert data, so not `Reverts`. -/
theorem assert_halts (s : Evm.State) :
    HaltsWith p (Assert.body p) [] [.bool false] s .invalid s := by
  intro h start
  have run := assertFalse_law ext h
  rw [applyFunction_of_instance (Assert.instance_eq p ext)] at run
  exact ⟨_, EvalM.faults_iff_outcome.mpr run, start⟩

theorem revertEmpty_reverts (s : Evm.State) :
    Reverts p (RevertEmpty.body p) [] [] s [] := by
  solcore_project RevertEmpty
end

open Determinism in
local instance basicsAdmission : FormAdmission := .withFaults
open Determinism
local notation "std" => Sol.Std.program

/-- Every run of `assert(true)` returns and leaves the state. -/
theorem assert_every (s : Evm.State) :
    EntryReturns std (Assert.body std) [] [.bool true] s .unit s :=
  Returns.atEntry Sol.Std.faultCatalog (std_function_frame Assert) rfl (assert_returns (.refl _) s)

/-- Every run of `revertEmpty()` reverts with empty data. -/
theorem revertEmpty_every (s : Evm.State) :
    EntryRevertsExact std (RevertEmpty.body std) [] [] s [] :=
  Reverts.atEntryExact Sol.Std.faultCatalog (std_function_frame RevertEmpty) rfl (revertEmpty_reverts (.refl _) s)

local notation "fstId" => Sol.Std.std.fst.id
local notation "sndId" => Sol.Std.std.snd.id

solcore_data fstBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  functionBodyInstance p Sol.Std.std.fst.definition (instantiate Sol.Std.std.fst.signature [a, b])
solcore_data sndBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  functionBodyInstance p Sol.Std.std.snd.definition (instantiate Sol.Std.std.snd.signature [a, b])

-- The pattern binders: `a` of `fst` at the first type, `b` of `snd` at the second.
solcore_data fstBinder : TypeSystem.Ty → TypedBinder := fun a =>
  { id := ⟨fstId, 1⟩, name := "a", scheme := .mono a }
solcore_data sndBinder : TypeSystem.Ty → TypedBinder := fun b =>
  { id := ⟨sndId, 1⟩, name := "b", scheme := .mono b }

/-- `fst` returns the first component at every pair of types whose parameter and pattern binder
are admitted. A prepared `fst` gives both as its facts `extendsInputs` and `bind1`. -/
theorem fst_law {p : Program} (_ext : Sol.Std.program.Extends p) (a b : TypeSystem.Ty)
    (valid : InputsAdmitted (fstBody p a b))
    (bound : (extendBinder? fstId (inputContext (fstBody p a b)) (fstBinder a)).isSome)
    (x y : Value) (h : Heap) :
    CallOutcome (invokeBody p (fstBody p a b) [] [.product x y]) h (.ok x) h.evm := by
  solcore_trace

/-- `snd` returns the second component, under the same two admissions as `fst_law`. -/
theorem snd_law {p : Program} (_ext : Sol.Std.program.Extends p) (a b : TypeSystem.Ty)
    (valid : InputsAdmitted (sndBody p a b))
    (bound : (extendBinder? sndId (inputContext (sndBody p a b)) (sndBinder b)).isSome)
    (x y : Value) (h : Heap) :
    CallOutcome (invokeBody p (sndBody p a b) [] [.product x y]) h (.ok y) h.evm := by
  solcore_trace

end Solcore.Prove.StdLaws
