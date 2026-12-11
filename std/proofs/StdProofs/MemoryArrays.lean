import StdProofs.Memory

/-! Memory arrays of words, `memory(DynArray(t))` for a one-word `t`, laid out as `HoldsWords`
says: allocation (`allocateDynamicArray`, `newArrayP`, `newArray`, `arrayLitNew`), the checked
element reference (`LValueIdxAccess`, `lidx`, `memref`'s `CanWrite` and `CanStore`), reads and
writes (`IndexAccess`, `RValueIdxAccess`, `ridx`, `arrayLitInit`) and `Length`.

`solcore_memory_array T at ty using enc with td` proves them at the element type `ty`, whose
values are `enc w` and whose `Typedef<word>` evidence is `td`, from the registered laws of `ty`'s
`Typedef` rep and abs; the index type is `uint256`. It runs below at `uint256`, `word` and
`bytes32`, whose `Typedef.abs` returns the word unchecked, and at the memory references
`memory(DynArray(uint256))`, `memory(string)` and `memory(bytes)`. An index at or past the
length panics with `0x32`; a length at or past `arrayLimit`, or an allocation whose end wraps,
with `0x41`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow storeAt)

-- The type `DynArray(t)`.
solcore_data arrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t => TypeSystem.Ty.nominal Sol.Std.std.DynArray.id [t]
-- The type `memory(DynArray(t))`.
solcore_data memArrayTy : TypeSystem.Ty → TypeSystem.Ty := fun t =>
  TypeSystem.Ty.nominal Sol.Std.std.memory.id [arrayTy t]
-- The type `memref(t)` of a checked element reference.
solcore_data memrefTy : TypeSystem.Ty → TypeSystem.Ty := fun t => TypeSystem.Ty.nominal Sol.Std.std.memref.id [t]
/-- The memory array of `t` at `ptr`. -/
noncomputable abbrev memArray (t : TypeSystem.Ty) (ptr : Word) : Value := storageRef Sol.Std.std.memory.id (arrayTy t) ptr
/-- The reference to the element of type `t` at address `a`. -/
noncomputable abbrev memRef (t : TypeSystem.Ty) (a : Word) : Value := storageRef Sol.Std.std.memref.id t a

/-- An element reference as the value it is; it opens a `memref` without opening the element
values beside it. -/
theorem memRef_constructed (t : TypeSystem.Ty) (a : Word) :
    storageRef Sol.Std.std.memref.id t a = .constructed ⟨⟨Sol.Std.std.memref.id, 0⟩,
      [(⟨Sol.Std.std.memref.id, 0⟩, t)], [.word], TypeSystem.Ty.nominal Sol.Std.std.memref.id [t]⟩ [.word a] := rfl

/-- Solidity's panic code of an index or slice bound outside an array. -/
def boundsCode := Word.ofNatModulo 0x32
/-- An index check's outcome: `v` inside the array, else `Panic(0x32)`. -/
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

-- `uint256`'s `Typedef<word>` evidence, the index type's.
solcore_data memTypedefUint : TraitEvidence := discharge Sol.Std.std.«impl#Typedef<uint256,word>».signature [] []

/-- Laws of `IndexAccess`, `LValueIdxAccess`, `RValueIdxAccess`, `lidx`, `ridx`, `memref`'s
`CanWrite` and `CanStore`, `Length`, `allocateDynamicArray`, `newArrayP`, `newArray`,
`arrayLitNew` and `arrayLitInit` at the element type `ty` (values `enc w`, `Typedef<word>`
evidence `td`), indexed by `uint256`. The `T` in each name tells the instances apart: `MemGetT`
and `memGetT_law`, and so on. -/
syntax "solcore_memory_array " ident " at " term " using " term " with " term : command

/-! The helpers the array bodies call, proved here for this file's runs only: their own laws
belong to std's word helpers. -/

solcore_prepare Sol.Std.std.out_of_bounds.definition as MemOutOfBounds
solcore_prepare Sol.Std.std.mulWord.definition as MemMulWord
solcore_prepare Sol.Std.std.«impl#Mul<word>».mul.definition as MemTimesWord
solcore_prepare Sol.Std.std.«impl#Div<word>».div.definition as MemDivWord

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem memOutOfBounds_law (h : Heap) :
    CallOutcome (applyFunction p MemOutOfBounds.instantiation [] []) h
      (.error (.fault (.halted (.revert (panicBytes boundsCode))))) (panicState boundsCode h.evm) := by
  solcore_run MemOutOfBounds [boundsCode]

theorem memMulWord_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p MemMulWord.instantiation [] [.word x, .word y]) h (.ok (.word (x.mul y))) h.evm := by
  solcore_run MemMulWord

theorem memTimesWord_law (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemTimesWord.body p) [] [.word x, .word y]) h (.ok (.word (x.mul y))) h.evm := by
  have m := memMulWord_law ext x y
  solcore_run MemTimesWord

theorem memDivWord_law (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemDivWord.body p) [] [.word x, .word y]) h (.ok (.word (x.udiv y))) h.evm := by
  solcore_run MemDivWord
end

attribute [local solcore_law] memOutOfBounds_law memTimesWord_law memDivWord_law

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

def memArrayPrepare (tag : Ident) (ty _enc td : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  let impl := mkIdent `Sol.Std.std.«impl#Typedef<memory($0),word>»
  elabCommand (← `(solcore_word_rep $impl:ident as $(N.rep) at [arrayTy $ty]
    using memArray $ty))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as $(N.abs) at [arrayTy $ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#LValueIdxAccess<(memory(DynArray($0)),$1),memref($0)>».lookup.definition
    as $(N.lookup) at [$ty, uintTy] with evidenceDictionary [memTypedefUint]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanWrite<memref($0),$0>».write.definition as $(N.write)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».load.definition as $(N.load)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanStore<memref($0),$0>».store.definition as $(N.store)
    at [$ty] with evidenceDictionary [$td, discharge Sol.Std.std.«impl#CanWrite<memref($0),$0>».signature [$ty] [$td]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.lidx.definition as $(N.lidx) at [memArrayTy $ty, uintTy, memrefTy $ty]
    with evidenceDictionary [discharge Sol.Std.std.«impl#LValueIdxAccess<(memory(DynArray($0)),$1),memref($0)>».signature
      [$ty, uintTy] [memTypedefUint]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#IndexAccess<memory(DynArray($0)),$0>».get.definition as $(N.get)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#IndexAccess<memory(DynArray($0)),$0>».set.definition as $(N.set)
    at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Length<memory(DynArray($0))>».length.definition as $(N.length) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(memory(DynArray($0)),$1),$0>».lookup.definition
    as $(N.rlookup) at [$ty, uintTy] with evidenceDictionary [$td, memTypedefUint]))
  elabCommand (← `(solcore_prepare Sol.Std.std.ridx.definition as $(N.ridx) at [memArrayTy $ty, uintTy, $ty]
    with evidenceDictionary [discharge Sol.Std.std.«impl#RValueIdxAccess<(memory(DynArray($0)),$1),$0>».signature
      [$ty, uintTy] [$td, memTypedefUint]]))
  elabCommand (← `(solcore_prepare Sol.Std.std.allocateDynamicArray.definition as $(N.alloc) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.newArrayP.definition as $(N.newP) at [$ty]))
  elabCommand (← `(solcore_prepare Sol.Std.std.newArray.definition as $(N.new) at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.arrayLitNew.definition as $(N.litNew) at [$ty] with evidenceDictionary [$td]))
  elabCommand (← `(solcore_prepare Sol.Std.std.arrayLitInit.definition as $(N.litInit) at [$ty] with evidenceDictionary [$td]))

def memArrayRefs (tag : Ident) (ty enc _td : Term) : CommandElabM Unit := do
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

def memArrayReads (tag : Ident) (ty enc _td : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  -- Reads and writes of element `i`.
  elabCommand (← `(
    /-- `IndexAccess.get(arr, i)`: element `i`, or `Panic(0x32)` at or past the length. -/
    @[solcore_law] theorem $(memLawOf N.get) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (invokeBody p ($(memBodyOf N.get) p) $(memEvidenceOf N.get) [memArray $ty ptr, uintValue i]) h
          (indexResult inside ($enc (Evm.readWord h.evm.memory (ptr.val + 32 + 32 * i.val))))
          (indexState inside (grow h.evm (ptr.val + 32))
            (grow (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val + 32))) := by
      dsimp only
      have room : ptr.val + 32 ≤ wordModulus := by omega
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val
      · have lt : i.val < (Evm.readWord h.evm.memory ptr.val).val := inside
        have addr := elementAt_val ptr i _ lt fits
        have aroom : (elementAt ptr i).val + 32 ≤ wordModulus := by omega
        have ld (cells : List Cell) := $(memLawOf N.load) ext (elementAt ptr i) ⟨cells, grow h.evm (ptr.val + 32)⟩ aroom
        simp only [addr] at ld
        solcore_run $(N.get):ident [inside, indexResult, indexState, room]
      · solcore_run $(N.get):ident [inside, indexResult, indexState, room]))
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
  elabCommand (← `(
    /-- `RValueIdxAccess.lookup((arr, i))`: element `i`, as `IndexAccess.get`. -/
    @[solcore_law] theorem $(memLawOf N.rlookup) {p : Program} (ext : Sol.Std.program.Extends p) (ptr i : Word) (h : Heap)
        (fits : ptr.val + 32 * (1 + (Evm.readWord h.evm.memory ptr.val).val) ≤ wordModulus) :
        let inside := decide (i < Evm.readWord h.evm.memory ptr.val)
        CallOutcome (invokeBody p ($(memBodyOf N.rlookup) p) $(memEvidenceOf N.rlookup) [.product (memArray $ty ptr) (uintValue i)]) h
          (indexResult inside ($enc (Evm.readWord h.evm.memory (ptr.val + 32 + 32 * i.val))))
          (indexState inside (grow h.evm (ptr.val + 32))
            (grow (grow h.evm (ptr.val + 32)) (ptr.val + 32 + 32 * i.val + 32))) := by
      dsimp only
      have room : ptr.val + 32 ≤ wordModulus := by omega
      by_cases inside : i < Evm.readWord h.evm.memory ptr.val
      · have lt : i.val < (Evm.readWord h.evm.memory ptr.val).val := inside
        have addr := elementAt_val ptr i _ lt fits
        have aroom : (elementAt ptr i).val + 32 ≤ wordModulus := by omega
        have ld (cells : List Cell) := $(memLawOf N.load) ext (elementAt ptr i) ⟨cells, grow h.evm (ptr.val + 32)⟩ aroom
        simp only [addr] at ld
        solcore_run $(N.rlookup):ident [inside, indexResult, indexState, room]
      · solcore_run $(N.rlookup):ident [inside, indexResult, indexState, room]))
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

def memArrayAllocs (tag : Ident) (ty enc _td : Term) : CommandElabM Unit := do
  let N := memArrayNames tag
  -- Allocation.
  elabCommand (← `(
    @[solcore_law] theorem $(memLawOf N.abs) {p : Program} (ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(memBodyOf N.abs) p) [] [.word x]) h (.ok (memArray $ty x)) h.evm := by
      solcore_run $(N.abs):ident [storageRef]))
  elabCommand (← `(
    /-- `allocateDynamicArray(prx, n)`: the length word at the free pointer, the elements not written. -/
    @[solcore_law] theorem $(memLawOf N.alloc) {p : Program} (ext : Sol.Std.program.Extends p) (prx : Value) (n : Word)
        (h : Heap) :
        let short := decide (n < arrayLimit)
        let fits := decide (AddFits (freePtr h.evm) (arraySize n))
        CallOutcome (applyFunction p $(memInstOf N.alloc) [] [prx, .word n]) h
          (arrayResult short fits (memArray $ty (freePtr h.evm))) (dynArrayState short fits n h.evm) := by
      dsimp only
      by_cases short : n < arrayLimit
      · have below : ¬ (Word.maximum.udiv (Word.ofNatModulo 32) ≤ n) := Fin.not_le.mpr short
        have fold : (n.add (Word.ofNatModulo 1)).mul (Word.ofNatModulo 32) = arraySize n := rfl
        have ok' : (freePtr h.evm ≤ (freePtr h.evm).add (arraySize n)) = AddFits (freePtr h.evm) (arraySize n) := rfl
        by_cases ok : AddFits (freePtr h.evm) (arraySize n)
        · have size := arraySize_val n short
          have room : (freePtr h.evm).val + 32 ≤ wordModulus := by have := (addFits_iff _ _).mp ok; omega
          have store (cells : List Cell) := mstore_law ext (freePtr h.evm) n
            ⟨cells, allocState true (arraySize n) h.evm⟩ room
          simp only [allocState, if_true] at store
          solcore_run $(N.alloc):ident [short, ok, below, arrayResult, dynArrayState, allocResult, allocState, fold, ok',
            allocationCode]
        · solcore_run $(N.alloc):ident [short, ok, below, arrayResult, dynArrayState, allocResult, allocState, fold, ok',
            allocationCode]
      · have above : Word.maximum.udiv (Word.ofNatModulo 32) ≤ n := Fin.not_lt.mp short
        solcore_run $(N.alloc):ident [short, above, arrayResult, dynArrayState, allocationCode]))
  elabCommand (← `(
    /-- `newArrayP(prx, n)`: the length word at the free pointer and `n` zero elements. -/
    @[solcore_law] theorem $(memLawOf N.newP) {p : Program} (ext : Sol.Std.program.Extends p) (prx : Value) (n : Word)
        (h : Heap) (calldata : h.evm.call.calldata.length < wordModulus) :
        let short := decide (n < arrayLimit)
        let fits := decide (AddFits (freePtr h.evm) (arraySize n))
        CallOutcome (applyFunction p $(memInstOf N.newP) [] [prx, uintValue n]) h
          (arrayResult short fits (memArray $ty (freePtr h.evm))) (newArrayState short fits n h.evm) := by
      dsimp only
      by_cases short : n < arrayLimit
      · have below : ¬ (Word.maximum.udiv (Word.ofNatModulo 32) ≤ n) := Fin.not_le.mpr short
        have fold : (n.add (Word.ofNatModulo 1)).mul (Word.ofNatModulo 32) = arraySize n := rfl
        have ok' : (freePtr h.evm ≤ (freePtr h.evm).add (arraySize n)) = AddFits (freePtr h.evm) (arraySize n) := rfl
        by_cases ok : AddFits (freePtr h.evm) (arraySize n)
        · have size := arraySize_val n short
          have room : (freePtr h.evm).val + 32 ≤ wordModulus := by have := (addFits_iff _ _).mp ok; omega
          have store (cells : List Cell) := mstore_law ext (freePtr h.evm) n
            ⟨cells, zeroedState true (arraySize n) h.evm⟩ room
          simp only [zeroedState, if_true] at store
          solcore_run $(N.newP):ident [short, ok, below, arrayResult, newArrayState, allocResult, zeroedState, fold, ok',
            allocationCode]
        · solcore_run $(N.newP):ident [short, ok, below, arrayResult, newArrayState, allocResult, zeroedState, fold, ok',
            allocationCode]
      · have above : Word.maximum.udiv (Word.ofNatModulo 32) ≤ n := Fin.not_lt.mp short
        solcore_run $(N.newP):ident [short, above, arrayResult, newArrayState, allocationCode]))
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
    memArrayPrepare tag ty enc td
    memArrayRefs tag ty enc td
    memArrayReads tag ty enc td
    memArrayAllocs tag ty enc td

solcore_memory_array Uint at uintTy using uintValue with memTypedefUint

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

-- The `Typedef<word>` evidence of `word` and `bytes32`.
solcore_data memTypedefWord : TraitEvidence := discharge Sol.Std.std.«impl#Typedef<$0,$0>».signature [.word] []
solcore_data memTypedefBytes32 : TraitEvidence := discharge Sol.Std.std.«impl#Typedef<bytes32,word>».signature [] []

solcore_memory_array Word at (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word))
  using Value.word with memTypedefWord
solcore_memory_array Bytes32 at (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id))
  using RepBytes32.encode with memTypedefBytes32


/-! Nested arrays: the elements are memory references, `memory(DynArray(uint256))` (the arrays
`newNestedArray` builds), `memory(string)` and `memory(bytes)`. Their types are written out, as
the prepared bodies carry them. -/

-- The `Typedef<word>` evidence of `memory(DynArray(uint256))`, `memory(string)` and `memory(bytes)`.
solcore_data memTypedefArrayUint : TraitEvidence :=
  discharge Sol.Std.std.«impl#Typedef<memory($0),word>».signature [arrayTy uintTy] []
solcore_data memTypedefString : TraitEvidence :=
  discharge Sol.Std.std.«impl#Typedef<memory($0),word>».signature [.string] []
solcore_data memTypedefBytes : TraitEvidence :=
  discharge Sol.Std.std.«impl#Typedef<memory($0),word>».signature
    [TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)] []

solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as MemStringAbs at [.string]
solcore_prepare Sol.Std.std.«impl#Typedef<memory($0),word>».abs.definition as MemBytesAbs
  at [TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)]

@[solcore_law] theorem memStringAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemStringAbs.body p) [] [.word x]) h (.ok (RepMemoryString.encode x)) h.evm := by
  solcore_run MemStringAbs [RepMemoryString.encode, storageRef]

@[solcore_law] theorem memBytesAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (MemBytesAbs.body p) [] [.word x]) h
      (.ok (storageRef Sol.Std.std.memory.id
        (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) x)) h.evm := by
  solcore_run MemBytesAbs [storageRef]

solcore_memory_array ArrayUint at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.application
      (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.DynArray.id)) uintTy))
  using memArray uintTy with memTypedefArrayUint
solcore_memory_array String at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)))
  using RepMemoryString.encode with memTypedefString
solcore_memory_array Bytes at (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)))
  using storageRef Sol.Std.std.memory.id
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) with memTypedefBytes

end Solcore.Prove.StdLaws
