import StdProofs.CalldataArrays

/-! Slices: `arraySlice(base, start, len)`'s `Length` and its `RValueIdxAccess` lookup, and the
helpers the compiler lowers `a[s:e]`, `a[s:]`, `a[:e]` and `a[:]` to (`sliceRange`, `sliceFrom`,
`sliceTo`, `sliceAll`), at a collection type (`solcore_slices`).

`solcore_slices coll => v length lm Len lookup bm Base as L` takes the base's `Length` evidence
`lm` and prepared body `Len`, and the evidence `bm` and prepared body `Base` of its lookup by a
`uint256`; it proves `L.Length.law`, `L.Range.law`, … by `solcore_run`. The laws take the base's
length and element as premises, as outcomes that leave the state as it was (a calldata or storage
read). `start > end` or
`end > length` panics with `0x32`, as does an index at or past the slice's length. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary wrapped storageRef)
open Project.Entry (field)

-- `arraySlice(base, start, len)` over a collection of type `coll`.
solcore_data sliceValue : TypeSystem.Ty → Value → Word → Word → Value := fun coll base start len =>
  .constructed ⟨⟨Sol.Std.std.arraySlice.id, 0⟩, [(⟨Sol.Std.std.arraySlice.id, 0⟩, coll)], [coll, uintTy, uintTy],
    (TypeSystem.Ty.constructor (.declaration Sol.Std.std.arraySlice.id)).application coll⟩
    [base, uintValue start, uintValue len]

/-- `solcore_slices coll => v length lm Len lookup bm Base as L`: the slices of a collection `coll`
of `v`. The positional form `… using lm, Len, bm, Base as L` is the same command. -/
syntax "solcore_slices " term:max " => " term:max &" length " term:max ident &" lookup " term:max ident
  " as " ident : command
macro "solcore_slices " coll:term:max " => " v:term:max " using " lm:term ", " Len:ident ", " bm:term ", "
    Base:ident " as " L:ident : command =>
  `(solcore_slices $coll => $v length ($lm) $Len lookup ($bm) $Base as $L)

elab_rules : command
  | `(solcore_slices $coll => $v length $lenMember $Len lookup $baseMember $Base as $L) => do
    let part := field
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Length<arraySlice($0)>».length.definition as $(part L `Length) at [$coll]))
    elabCommand (← `(solcore_prepare Sol.Std.std.sliceRange.definition as $(part L `Range) at [$coll]
      with evidenceDictionary [$lenMember]))
    elabCommand (← `(solcore_prepare Sol.Std.std.sliceFrom.definition as $(part L `From) at [$coll]
      with evidenceDictionary [$lenMember]))
    elabCommand (← `(solcore_prepare Sol.Std.std.sliceTo.definition as $(part L `To) at [$coll]
      with evidenceDictionary [$lenMember]))
    elabCommand (← `(solcore_prepare Sol.Std.std.sliceAll.definition as $(part L `All) at [$coll]
      with evidenceDictionary [$lenMember]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#RValueIdxAccess<(arraySlice($0),$2),$1>».lookup.definition
      as $(part L `Lookup) at [$coll, $v, uintTy] with evidenceDictionary [$baseMember, RepUint.member]))
    elabCommand (← `(solcore_prepare Sol.Std.std.ridx.definition as $(part L `Ridx) at [$coll, uintTy, $v]
      with evidenceDictionary [$baseMember]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Length.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start len : Word) (h : Heap) :
        CallOutcome (invokeBody p ($(part L `Length.body) p) [] [sliceValue $coll base start len]) h
          (.ok (uintValue len)) h.evm := by
      solcore_run $(part L `Length):ident [sliceValue]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Range.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (n s e : Word) (h : Heap)
        (len : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Len `body) p) $(part Len `evidence) [base])
          ⟨cells,h.evm⟩ (.ok (uintValue n)) h.evm)
        (order : s ≤ e) (within : e ≤ n) :
        CallOutcome (applyFunction p $(part L `Range.instantiation) $(part L `Range.evidence) [base, uintValue s, uintValue e]) h
          (.ok (sliceValue $coll base s (e.sub s))) h.evm := by
      have notGt1 : ¬ e < s := Fin.not_lt.mpr order
      have notGt2 : ¬ n < e := Fin.not_lt.mpr within
      solcore_run $(part L `Range):ident [sliceValue, notGt1, notGt2, uint_constructed]))
    let panicked ← `(.error (.fault (.halted (.revert (panicBytes boundsCode)))))
    elabCommand (← `(@[solcore_law] theorem $(part L `Range.reversed) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (s e : Word) (h : Heap) (reversed : e < s) :
        CallOutcome (applyFunction p $(part L `Range.instantiation) $(part L `Range.evidence) [base, uintValue s, uintValue e]) h
          $panicked (panicState boundsCode h.evm) := by
      solcore_run $(part L `Range):ident [reversed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Range.past) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (n s e : Word) (h : Heap)
        (len : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Len `body) p) $(part Len `evidence) [base])
          ⟨cells,h.evm⟩ (.ok (uintValue n)) h.evm)
        (order : s ≤ e) (past : n < e) :
        CallOutcome (applyFunction p $(part L `Range.instantiation) $(part L `Range.evidence) [base, uintValue s, uintValue e]) h
          $panicked (panicState boundsCode h.evm) := by
      have notGt1 : ¬ e < s := Fin.not_lt.mpr order
      solcore_run $(part L `Range):ident [notGt1, past]))
    elabCommand (← `(@[solcore_law] theorem $(part L `From.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (n s : Word) (h : Heap)
        (len : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Len `body) p) $(part Len `evidence) [base])
          ⟨cells,h.evm⟩ (.ok (uintValue n)) h.evm)
        (order : s ≤ n) :
        CallOutcome (applyFunction p $(part L `From.instantiation) $(part L `From.evidence) [base, uintValue s]) h
          (.ok (sliceValue $coll base s (n.sub s))) h.evm := by
      have range (cells : List Cell) := $(part L `Range.law) ext base n s n ⟨cells,h.evm⟩ len order (Fin.le_refl n)
      solcore_run $(part L `From):ident))
    elabCommand (← `(@[solcore_law] theorem $(part L `To.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (n e : Word) (h : Heap)
        (len : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Len `body) p) $(part Len `evidence) [base])
          ⟨cells,h.evm⟩ (.ok (uintValue n)) h.evm)
        (within : e ≤ n) :
        CallOutcome (applyFunction p $(part L `To.instantiation) $(part L `To.evidence) [base, uintValue e]) h
          (.ok (sliceValue $coll base Word.zero e)) h.evm := by
      have range (cells : List Cell) := $(part L `Range.law) ext base n Word.zero e ⟨cells,h.evm⟩ len (Nat.zero_le e.val) within
      have zero : Word.ofNatModulo 0 = Word.zero := rfl
      solcore_run $(part L `To):ident [zero, Word.sub_zero, uint_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `All.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (n : Word) (h : Heap)
        (len : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Len `body) p) $(part Len `evidence) [base])
          ⟨cells,h.evm⟩ (.ok (uintValue n)) h.evm) :
        CallOutcome (applyFunction p $(part L `All.instantiation) $(part L `All.evidence) [base]) h
          (.ok (sliceValue $coll base Word.zero n)) h.evm := by
      have range (cells : List Cell) := $(part L `Range.law) ext base n Word.zero n ⟨cells,h.evm⟩ len (Nat.zero_le n.val) (Fin.le_refl n)
      have zero : Word.ofNatModulo 0 = Word.zero := rfl
      solcore_run $(part L `All):ident [zero, Word.sub_zero, uint_constructed]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start len i : Word) (h : Heap) (v : Value) (s : Evm.State) (inside : i < len)
        (get : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Base `body) p) $(part Base `evidence)
          [.product base (uintValue (start.add i))]) ⟨cells,h.evm⟩ (.ok v) s) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (sliceValue $coll base start len) (uintValue i)]) h (.ok v) s := by
      have notGe : ¬ len ≤ i := Fin.not_le.mpr inside
      solcore_run $(part L `Lookup):ident [sliceValue, notGe, uint_constructed, $(part L `Ridx):ident]))
    elabCommand (← `(@[solcore_law] theorem $(part L `Lookup.outside) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start len i : Word) (h : Heap) (outside : len ≤ i) :
        CallOutcome (invokeBody p ($(part L `Lookup.body) p) $(part L `Lookup.evidence)
          [.product (sliceValue $coll base start len) (uintValue i)]) h $panicked (panicState boundsCode h.evm) := by
      solcore_run $(part L `Lookup):ident [sliceValue, outside]))

/-! A calldata array of `uint256`. -/

solcore_slices UintCalldata.decoderType => uintTy
  length (discharge Sol.Std.std.«impl#Length<calldata(array($0))>».signature [uintTy] []) UintCalldataArray.Length
  lookup (discharge Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».signature [uintTy, uintTy, uintTy]
    [UintElement.member, UintCalldata.elemMember, RepUint.member]) UintCalldata.Lookup
  as UintCalldataSlice
end Solcore.Prove.StdLaws
