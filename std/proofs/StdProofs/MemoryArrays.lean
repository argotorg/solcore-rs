import StdProofs.Memory
import StdProofs.WordHelpers

/-! Memory arrays of words, `memory(DynArray(t))` for a one-word `t`, laid out as `HoldsWords`
says: allocation (`allocateDynamicArray`, `newArrayP`, `newArray`, `arrayLitNew`), the checked
element reference (`LValueIdxAccess`, `lidx`, `memref`'s `CanWrite` and `CanStore`), reads and
writes (`IndexAccess`, `RValueIdxAccess`, `ridx`, `arrayLitInit`) and `Length`.

`solcore_memory_array T at ty using enc with td` proves them at the element type `ty`, whose
values are `enc w` and whose `Typedef<word>` evidence is `td`, from the registered laws of `ty`'s
`Typedef` rep and abs; the index type is `uint256`. It prepares `MemGetT`, `MemSetT`, … and proves
`memGetT_law`, `memSetT_law`, … (the names `ToArray` builds), each by `solcore_run`; a read by
index and an allocation by length share one proof each (`memArrayRead`, `memArrayAlloc`). It runs
below at `uint256`, `word` and `bytes32`, whose `Typedef.abs` returns the word unchecked, and at the memory references
`memory(DynArray(uint256))`, `memory(string)` and `memory(bytes)`. An index at or past the
length panics with `0x32`; a length at or past `arrayLimit`, or an allocation whose end wraps,
with `0x41`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)
open StdTypes

-- The type `DynArray(t)`.
solcore_data dynArrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t => TypeSystem.Ty.nominal Sol.Std.std.DynArray.id [t]
@[deprecated dynArrayTy (since := "2026-12-12")]
noncomputable abbrev arrayTy : TypeSystem.Ty → TypeSystem.Ty := dynArrayTy
-- The type `memory(DynArray(t))`.
solcore_data memArrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t =>
  TypeSystem.Ty.nominal Sol.Std.std.memory.id [dynArrayTy t]
-- The type `memref(t)` of a checked element reference.
solcore_data memrefTy : TypeSystem.Ty → TypeSystem.Ty := fun t => TypeSystem.Ty.nominal Sol.Std.std.memref.id [t]
/-- The memory array of `t` at `ptr`. -/
noncomputable abbrev memArray (t : TypeSystem.Ty) (ptr : Word) : Value := storageRef Sol.Std.std.memory.id (dynArrayTy t) ptr
/-- The reference to the element of type `t` at address `a`. -/
noncomputable abbrev memRef (t : TypeSystem.Ty) (a : Word) : Value := storageRef Sol.Std.std.memref.id t a

/-- An element reference as the value it is; it opens a `memref` without opening the element
values beside it. -/
@[solcore_constructed] theorem memRef_constructed (t : TypeSystem.Ty) (a : Word) :
    storageRef Sol.Std.std.memref.id t a = .constructed ⟨⟨Sol.Std.std.memref.id, 0⟩,
      [(⟨Sol.Std.std.memref.id, 0⟩, t)], [.word], TypeSystem.Ty.nominal Sol.Std.std.memref.id [t]⟩ [.word a] := rfl

/-- An index check's outcome: `v` inside the array, else `Panic(0x32)` (`boundsCode`, the code of
`out_of_bounds`). -/
def indexResult (inside : Bool) (v : Value) : Except Stop Value :=
  if inside then .ok v else .error (.fault (.halted (.revert (panicBytes boundsCode))))
/-- An index check's state: `t` inside the array, else the panic over `s`, the state of the check. -/
def indexState (inside : Bool) (s t : Evm.State) : Evm.State := if inside then t else panicState boundsCode s

/-- The longest array std allocates: a length at or above `~0 / 32` panics with `0x41`. -/
def arrayLimit : Word := Word.maximum.udiv (Word.ofNatModulo 32)
/-- The bytes of an array of `n` words with its length word, as the code computes them. -/
def arraySize (n : Word) : Word := (n.add (Word.ofNatModulo 1)).mul (Word.ofNatModulo 32)

theorem arraySize_val (n : Word) (short : n < arrayLimit) : (arraySize n).val = 32 * (n.val + 1) := by
  have lim : arrayLimit.val = (wordModulus - 1) / 32 := rfl
  have lt : n.val < (wordModulus - 1) / 32 := lim ▸ short
  have one : (n.add (Word.ofNatModulo 1)).val = n.val + 1 := by
    show (n.val + (1 : Nat) % wordModulus) % wordModulus = _
    rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (by omega)]
  show ((n.add (Word.ofNatModulo 1)).val * ((32 : Nat) % wordModulus)) % wordModulus = _
  rw [one, Nat.mod_eq_of_lt (a := 32) (by decide), Nat.mod_eq_of_lt (by omega)]; omega

/-- An array allocation's outcome: the array at the old free pointer, unless the length is at or
past `arrayLimit` or the end wraps, which panic with `0x41`. -/
def arrayResult (short fits : Bool) (v : Value) : Except Stop Value :=
  if short && fits then .ok v else .error (.fault (.halted (.revert (panicBytes allocationCode))))
/-- The state `allocateDynamicArray(_, n)` leaves: the length word at the old free pointer; the
elements are not written. -/
def dynArrayState (short fits : Bool) (n : Word) (s : Evm.State) : Evm.State :=
  if short then (if fits then storeAt (allocState true (arraySize n) s) (freePtr s).val n
    else panicState allocationCode (grow s 96)) else panicState allocationCode s
/-- The state `newArray(n)` leaves: the allocation zeroed, then the length word. -/
def newArrayState (short fits : Bool) (n : Word) (s : Evm.State) : Evm.State :=
  if short then (if fits then storeAt (zeroedState true (arraySize n) s) (freePtr s).val n
    else panicState allocationCode (grow s 96)) else panicState allocationCode s

-- `uint256`'s `Typedef<word>` evidence, the index type's: `RepUint.member`, by this name for the
-- files that use it.
solcore_data memTypedefUint : TraitEvidence := RepUint.member

/-- Laws of `IndexAccess`, `LValueIdxAccess`, `RValueIdxAccess`, `lidx`, `ridx`, `memref`'s
`CanWrite` and `CanStore`, `Length`, `allocateDynamicArray`, `newArrayP`, `newArray`,
`arrayLitNew` and `arrayLitInit` at the element type `ty` (values `enc w`, `Typedef<word>`
evidence `td`), indexed by `uint256`. The `T` in each name tells the instances apart: `MemGetT`
and `memGetT_law`, and so on. -/
syntax "solcore_memory_array " ident " at " term " using " term " with " term : command

/-- The names `solcore_memory_array T` gives: the prepared bodies `MemLookupT`, …, their laws
`memLookupT_law`, …. -/
structure MemArrayNames where
  (lookup write load store lidx get set length rlookup ridx rep abs alloc newP new litNew litInit : Ident)

def memArrayNames (tag : Ident) : MemArrayNames :=
  let t := tag.getId.toString
  let n (s : String) : Ident := mkIdentFrom tag (Name.mkSimple ("Mem" ++ s ++ t))
  ⟨n "Lookup", n "Write", n "Load", n "Store", n "Lidx", n "Get", n "Set", n "Length", n "RLookup", n "Ridx",
    n "Rep", n "Abs", n "AllocArray", n "NewArrayP", n "NewArray", n "LitNew", n "LitInit"⟩

/-- The law's name of a prepared body: `MemGetT` gives `memGetT_law`. -/
def memLawOf (i : Ident) : Ident := mkIdentFrom i (Name.mkSimple ("mem" ++ (i.getId.toString.drop 3) ++ "_law"))
def memBodyOf (i : Ident) : Ident := mkIdentFrom i (i.getId ++ `body)
def memEvidenceOf (i : Ident) : Ident := mkIdentFrom i (i.getId ++ `evidence)
def memInstOf (i : Ident) : Ident := mkIdentFrom i (i.getId ++ `instantiation)

/-- The law of an element read by index, `IndexAccess.get(arr, i)` or (`pair`) the
`RValueIdxAccess.lookup((arr, i))` that reads as it: element `i` through `load`'s law, or
`Panic(0x32)` at or past the length. -/
def memArrayRead (prep load : Ident) (ty enc : Term) (pair : Bool) : CommandElabM Unit := do
  let args ← if pair then `([.product (memArray $ty ptr) (uintValue i)]) else `([memArray $ty ptr, uintValue i])
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf prep) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (invokeBody p ($(memBodyOf prep) p) $(memEvidenceOf prep) $args) h
          (indexResult inside ($enc (Evm.readWord h.evm.memory (ptr.val + 32 + 32 * i.val))))
          (indexState inside (grow h.evm (ptr.val + 32))
            (grow (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val + 32))) := by
      dsimp only
      have room : ptr.val + 32 ≤ wordModulus := by omega
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val
      · have lt : i.val < (Evm.readWord h.evm.memory ptr.val).val := inside
        have addr := elementAt_val ptr i _ lt fits
        have aroom : (elementAt ptr i).val + 32 ≤ wordModulus := by omega
        have ld (cells : List Cell) := $(memLawOf load) ext (elementAt ptr i) ⟨cells, grow h.evm (ptr.val + 32)⟩ aroom
        simp only [addr] at ld
        solcore_run $prep:ident [inside, indexResult, indexState, room]
      · solcore_run $prep:ident [inside, indexResult, indexState, room]))

/-- The law of an allocation by length: `allocateDynamicArray(prx, n)` writes the length word at the
free pointer and leaves the elements unwritten; `newArrayP(prx, n)` (`zeroed`) first zeroes them.
A length at or past `arrayLimit`, or an end that wraps, panics with `0x41`. -/
def memArrayAlloc (prep : Ident) (ty : Term) (zeroed : Bool) : CommandElabM Unit := do
  let length ← if zeroed then `(uintValue n) else `(.word n)
  let premises : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← if zeroed then
      pure #[← `(bracketedBinder| (calldata : h.evm.call.calldata.length < wordModulus))] else pure #[]
  let after := mkIdent (if zeroed then `zeroedState else `allocState)
  let state := mkIdent (if zeroed then `newArrayState else `dynArrayState)
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf prep) {p : Program} (ext : Sol.Std.program.Extends p) (prx : Value) (n : Word)
        (h : Heap) $premises:bracketedBinder* :
        let short := decide (n < arrayLimit)
        let fits := decide (AddFits (freePtr h.evm) (arraySize n))
        CallOutcome (applyFunction p $(memInstOf prep) [] [prx, $length]) h
          (arrayResult short fits (memArray $ty (freePtr h.evm))) ($state short fits n h.evm) := by
      dsimp only
      by_cases short : n < arrayLimit
      · have below : ¬ (Word.maximum.udiv (Word.ofNatModulo 32) ≤ n) := Fin.not_le.mpr short
        have fold : (n.add (Word.ofNatModulo 1)).mul (Word.ofNatModulo 32) = arraySize n := rfl
        have ok' : (freePtr h.evm ≤ (freePtr h.evm).add (arraySize n)) = AddFits (freePtr h.evm) (arraySize n) := rfl
        by_cases ok : AddFits (freePtr h.evm) (arraySize n)
        · have size := arraySize_val n short
          have room : (freePtr h.evm).val + 32 ≤ wordModulus := by have := (addFits_iff _ _).mp ok; omega
          have store (cells : List Cell) := mstore_law ext (freePtr h.evm) n
            ⟨cells, $after true (arraySize n) h.evm⟩ room
          simp only [$after:ident, if_true] at store
          solcore_run $prep:ident [short, ok, below, arrayResult, $state:ident, allocResult, $after:ident, fold, ok',
            allocationCode]
        · solcore_run $prep:ident [short, ok, below, arrayResult, $state:ident, allocResult, $after:ident, fold, ok',
            allocationCode]
      · have above : Word.maximum.udiv (Word.ofNatModulo 32) ≤ n := Fin.not_lt.mp short
        solcore_run $prep:ident [short, above, arrayResult, $state:ident, allocationCode]))

def memArrayPrepare (tag : Ident) (ty td : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  let impl := mkIdent `Sol.Std.std.«impl#Typedef<memory($0),word>»
  elabCommand (← `(solcore_word_rep $impl:ident as $(N.rep) at [dynArrayTy $ty]
    using memArray $ty))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as $(N.abs) at [dynArrayTy $ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#LValueIdxAccess<(memory(DynArray($0)),$1),memref($0)>».lookup.definition
    as $(N.lookup) at [$ty, uintTy] with evidenceDictionary [RepUint.member]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanWrite<memref($0),$0>».write.definition as $(N.write)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».load.definition as $(N.load)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».store.definition as $(N.store)
    at [$ty] with evidenceDictionary [$td, discharge Sol.Std.std.«impl#CanWrite<memref($0),$0>».signature [$ty] [$td]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.lidx.definition as $(N.lidx) at [memArrayTy $ty, uintTy, memrefTy $ty]
    with evidenceDictionary [discharge Sol.Std.std.«impl#LValueIdxAccess<(memory(DynArray($0)),$1),memref($0)>».signature
      [$ty, uintTy] [RepUint.member]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#IndexAccess<memory(DynArray($0)),$0>».get.definition as $(N.get)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#IndexAccess<memory(DynArray($0)),$0>».set.definition as $(N.set)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Length<memory(DynArray($0))>».length.definition as $(N.length) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(memory(DynArray($0)),$1),$0>».lookup.definition
    as $(N.rlookup) at [$ty, uintTy] with evidenceDictionary [$td, RepUint.member]))
  elabCommand (← `(solcore_prepare Sol.Std.std.ridx.definition as $(N.ridx) at [memArrayTy $ty, uintTy, $ty]
    with evidenceDictionary [discharge Sol.Std.std.«impl#RValueIdxAccess<(memory(DynArray($0)),$1),$0>».signature
      [$ty, uintTy] [$td, RepUint.member]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.allocateDynamicArray.definition as $(N.alloc) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.newArrayP.definition as $(N.newP) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.newArray.definition as $(N.new) at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.arrayLitNew.definition as $(N.litNew) at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.arrayLitInit.definition as $(N.litInit) at [$ty] with evidenceDictionary [$td]))

def memArrayRefs (tag : Ident) (ty enc : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  -- The element reference: checked lookup, write, load and store.
  elabCommand (← `(
    /-- `(arr, i)`'s element reference: element `i`'s address after the check against the length word. -/
    @[solcore_law] theorem $(memLawOf N.lookup) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (room : ptr.val + 32 ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (invokeBody p ($(memBodyOf N.lookup) p) $(memEvidenceOf N.lookup) [.product (memArray $ty ptr) (uintValue i)]) h
          (indexResult inside (memRef $ty (elementAt ptr i)))
          (indexState inside (grow h.evm (ptr.val + 32)) (grow h.evm (ptr.val + 32))) := by
      dsimp only
      have load (h : Heap) := mload_law ext ptr h room
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val
      · solcore_run $(N.lookup):ident [inside, indexResult, indexState, elementAt, Fin.not_le.mpr inside]
      · solcore_run $(N.lookup):ident [inside, indexResult, indexState, elementAt, Fin.not_lt.mp inside]))
  elabCommand (← `(
    /-- Writing through an element reference stores the element's word. -/
    @[solcore_law] theorem $(memLawOf N.write) {p : Program} (ext : Sol.Std.program.Extends p) (a v : Word) (h : Heap)
        (room : a.val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(memBodyOf N.write) p) $(memEvidenceOf N.write) [memRef $ty a, $enc v]) h
          (.ok .unit) (storeAt h.evm a.val v) := by
      have store (h : Heap) := mstore_law ext a v h room
      solcore_run $(N.write):ident [memRef_constructed]))
  elabCommand (← `(
    /-- Reading through an element reference loads the element's word. -/
    @[solcore_law] theorem $(memLawOf N.load) {p : Program} (ext : Sol.Std.program.Extends p) (a : Word) (h : Heap)
        (room : a.val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(memBodyOf N.load) p) $(memEvidenceOf N.load) [memRef $ty a]) h
          (.ok ($enc (Evm.readWord h.evm.memory a.val))) (grow h.evm (a.val + 32)) := by
      have load (h : Heap) := mload_law ext a h room
      solcore_run $(N.load):ident [storageRef]))
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf N.store) {p : Program} (ext : Sol.Std.program.Extends p) (a v : Word) (h : Heap)
        (room : a.val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(memBodyOf N.store) p) $(memEvidenceOf N.store) [memRef $ty a, $enc v]) h
          (.ok .unit) (storeAt h.evm a.val v) := by
      have w (cells : List Cell) := $(memLawOf N.write) ext a v ⟨cells, h.evm⟩ room
      solcore_run $(N.store):ident))
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf N.lidx) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (room : ptr.val + 32 ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (applyFunction p $(memInstOf N.lidx) $(memEvidenceOf N.lidx) [memArray $ty ptr, uintValue i]) h
          (indexResult inside (memRef $ty (elementAt ptr i)))
          (indexState inside (grow h.evm (ptr.val + 32)) (grow h.evm (ptr.val + 32))) := by
      dsimp only
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val <;>
        solcore_run $(N.lidx):ident [inside, indexResult, indexState]))

def memArrayReads (tag : Ident) (ty enc : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  -- Reads and writes of element `i`.
  memArrayRead N.get N.load ty enc false
  elabCommand (← `(
    /-- `IndexAccess.set(arr, i, v)`: element `i`'s word becomes `v`'s, or `Panic(0x32)`. -/
    @[solcore_law] theorem $(memLawOf N.set) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i v : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (invokeBody p ($(memBodyOf N.set) p) $(memEvidenceOf N.set) [memArray $ty ptr, uintValue i, $enc v]) h
          (indexResult inside .unit)
          (indexState inside (grow h.evm (ptr.val + 32))
            (storeAt (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val) v)) := by
      dsimp only
      have room : ptr.val + 32 ≤ wordModulus := by omega
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val
      · have lt : i.val < (Evm.readWord h.evm.memory ptr.val).val := inside
        have addr := elementAt_val ptr i _ lt fits
        have aroom : (elementAt ptr i).val + 32 ≤ wordModulus := by omega
        have st (cells : List Cell) := $(memLawOf N.store) ext (elementAt ptr i) v ⟨cells, grow h.evm (ptr.val + 32)⟩ aroom
        simp only [addr] at st
        solcore_run $(N.set):ident [inside, indexResult, indexState, room]
      · solcore_run $(N.set):ident [inside, indexResult, indexState, room]))
  elabCommand (← `(
    /-- `Length.length(arr)`: the length word. -/
    @[solcore_law] theorem $(memLawOf N.length) {p : Program} (ext : Sol.Std.program.Extends p) (ptr : Word) (h : Heap)
        (room : ptr.val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(memBodyOf N.length) p) [] [memArray $ty ptr]) h
          (.ok (uintValue (Evm.readWord h.evm.memory ptr.val))) (grow h.evm (ptr.val + 32)) := by
      have load (h : Heap) := mload_law ext ptr h room
      solcore_run $(N.length):ident))
  memArrayRead N.rlookup N.load ty enc true
  elabCommand (← `(
    /-- `ridx(arr, i)`: element `i`, as `IndexAccess.get`. -/
    @[solcore_law] theorem $(memLawOf N.ridx) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (applyFunction p $(memInstOf N.ridx) $(memEvidenceOf N.ridx) [memArray $ty ptr, uintValue i]) h
          (indexResult inside ($enc (Evm.readWord h.evm.memory (ptr.val + 32 + 32 * i.val))))
          (indexState inside (grow h.evm (ptr.val + 32))
            (grow (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val + 32))) := by
      dsimp only
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val <;>
        solcore_run $(N.ridx):ident [inside, indexResult, indexState]))

def memArrayAllocs (tag : Ident) (ty enc : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  -- Allocation.
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf N.abs) {p : Program} (ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(memBodyOf N.abs) p) [] [.word x]) h (.ok (memArray $ty x)) h.evm := by
      solcore_run $(N.abs):ident [storageRef]))
  memArrayAlloc N.alloc ty false
  memArrayAlloc N.newP ty true
  elabCommand (← `(
    /-- `newArray(n)`: as `newArrayP`. -/
    @[solcore_law] theorem $(memLawOf N.new) {p : Program} (ext : Sol.Std.program.Extends p) (n : Word) (h : Heap)
        (calldata : h.evm.call.calldata.length < wordModulus) :
        let short := decide (n < arrayLimit)
        let fits := decide (AddFits (freePtr h.evm) (arraySize n))
        CallOutcome (applyFunction p $(memInstOf N.new) $(memEvidenceOf N.new) [uintValue n]) h
          (arrayResult short fits (memArray $ty (freePtr h.evm))) (newArrayState short fits n h.evm) := by
      dsimp only
      have ok' : (freePtr h.evm ≤ (freePtr h.evm).add (arraySize n)) = AddFits (freePtr h.evm) (arraySize n) := rfl
      by_cases short : n < arrayLimit <;> by_cases ok : AddFits (freePtr h.evm) (arraySize n) <;>
        solcore_run $(N.new):ident [short, ok, ok', arrayResult, newArrayState]))
  elabCommand (← `(
    /-- `arrayLitNew(n)`, the first step of an array literal: as `allocateDynamicArray`. -/
    @[solcore_law] theorem $(memLawOf N.litNew) {p : Program} (ext : Sol.Std.program.Extends p) (n : Word) (h : Heap) :
        let short := decide (n < arrayLimit)
        let fits := decide (AddFits (freePtr h.evm) (arraySize n))
        CallOutcome (applyFunction p $(memInstOf N.litNew) $(memEvidenceOf N.litNew) [uintValue n]) h
          (arrayResult short fits (memArray $ty (freePtr h.evm))) (dynArrayState short fits n h.evm) := by
      dsimp only
      have ok' : (freePtr h.evm ≤ (freePtr h.evm).add (arraySize n)) = AddFits (freePtr h.evm) (arraySize n) := rfl
      by_cases short : n < arrayLimit <;> by_cases ok : AddFits (freePtr h.evm) (arraySize n) <;>
        solcore_run $(N.litNew):ident [short, ok, ok', arrayResult, dynArrayState]))
  elabCommand (← `(
    /-- `arrayLitInit(arr, i, v)`, a step of an array literal: `set`, then the array. -/
    @[solcore_law] theorem $(memLawOf N.litInit) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i v : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (applyFunction p $(memInstOf N.litInit) $(memEvidenceOf N.litInit) [memArray $ty ptr, uintValue i, $enc v]) h
          (indexResult inside (memArray $ty ptr))
          (indexState inside (grow h.evm (ptr.val + 32))
            (storeAt (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val) v)) := by
      dsimp only
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val <;>
        solcore_run $(N.litInit):ident [inside, indexResult, indexState]))

elab_rules : command
  | `(solcore_memory_array $tag:ident at $ty using $enc with $td) => do
    memArrayPrepare tag ty td
    memArrayRefs tag ty enc
    memArrayReads tag ty enc
    memArrayAllocs tag ty enc

solcore_memory_array Uint at uintTy using uintValue with RepUint.member

/-! `MemoryType<uint256>.loadFromMemory`: a `uint256` read from memory. -/

solcore_prepare Sol.Std.std.«impl#MemoryType<uint256,uint256>».loadFromMemory.definition as MemLoadFromMemory

@[solcore_law] theorem memLoadFromMemory_law {p : Program} (_ext : Sol.Std.program.Extends p) (loc : Word) (h : Heap)
    (room : loc.val + 32 ≤ wordModulus) :
    CallOutcome (invokeBody p (MemLoadFromMemory.body p) [] [.proxy uintTy, .word loc]) h
      (.ok (uintValue (Evm.readWord h.evm.memory loc.val))) (grow h.evm (loc.val + 32)) := by
  solcore_run MemLoadFromMemory

/-! `word`'s `Typedef.abs`, which the arrays of words read through. -/

solcore_prepare Sol.Std.std.«impl#Typedef<$0,$0>».abs.definition as MemWordAbs at [.word]

@[solcore_law] theorem memWordAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemWordAbs.body p) [] [.word x]) h (.ok (.word x)) h.evm := by
  solcore_run MemWordAbs

-- The `Typedef<word>` evidence of `word` and `bytes32`: `RepWord.member` and `RepBytes32.member`, by
-- these names for the files that use them.
solcore_data memTypedefWord : TraitEvidence := RepWord.member
solcore_data memTypedefBytes32 : TraitEvidence := RepBytes32.member

solcore_memory_array Word at (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word))
  using Value.word with RepWord.member
solcore_memory_array Bytes32 at (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id))
  using RepBytes32.encode with RepBytes32.member


/-! Nested arrays: the elements are memory references, `memory(DynArray(uint256))` (the arrays
`newNestedArray` builds), `memory(string)` and `memory(bytes)`. Their types are written out, as
the prepared bodies carry them. -/

-- The `Typedef<word>` evidence of `memory(DynArray(uint256))`, `memory(string)` (`RepMemoryString.member`)
-- and `memory(bytes)`.
solcore_data memTypedefArrayUint : TraitEvidence :=
  discharge Sol.Std.std.«impl#Typedef<memory($0),word>».signature [dynArrayTy uintTy] []
@[deprecated RepMemoryString.member (since := "2026-12-12")]
noncomputable abbrev memTypedefString : TraitEvidence := RepMemoryString.member
solcore_data memTypedefBytes : TraitEvidence :=
  discharge Sol.Std.std.«impl#Typedef<memory($0),word>».signature [bytesTy] []

solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as MemStringAbs at [.string]
solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as MemBytesAbs at [bytesTy]

@[solcore_law] theorem memStringAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemStringAbs.body p) [] [.word x]) h (.ok (RepMemoryString.encode x)) h.evm := by
  solcore_run MemStringAbs [RepMemoryString.encode, storageRef]

@[solcore_law] theorem memBytesAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemBytesAbs.body p) [] [.word x]) h
      (.ok (storageRef Sol.Std.std.memory.id bytesTy x)) h.evm := by
  solcore_run MemBytesAbs [storageRef]

solcore_memory_array ArrayUint at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.application
      (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.DynArray.id)) uintTy))
  using memArray uintTy with memTypedefArrayUint
solcore_memory_array String at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)))
  using RepMemoryString.encode with RepMemoryString.member
solcore_memory_array Bytes at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    bytesTy)
  using storageRef Sol.Std.std.memory.id bytesTy with memTypedefBytes

end Solcore.Prove.StdLaws
