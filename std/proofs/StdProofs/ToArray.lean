import StdProofs.Slices
import StdProofs.Clear
import Solcore.Prove.Tactic.Loop

/-! `toArray(s)`: a slice copied into a new memory array of one-word elements.

The body reads the slice's length `n`, allocates `newArray(n)` at the free pointer `ptr`, then
for `i < n` writes `s[i]` into element `i`. When the allocation succeeds it returns the array at
`ptr`; the state is `newArray`'s with the `n` elements stored in order, `copyPrefix … n`, whose
memory holds the array (`copyPrefix_newArray_holds`, lane M's `HoldsWords`). Otherwise it panics
with `0x41` before the loop.

The loop has a law of its own (`L.Loop.law`), proved by `evalLoop_induction` as `Clear.lean`'s
is: with `r` rounds left, `i = n - r` and the state is `copyPrefix … i`, whose memory holds the
length word and the first `i` elements (`HoldsPrefix`, `copyPrefix_holds`). Each round reads the
length word (lidx's check, inside the array, so `copyPrefix_grow`), reads the base's element
`start + i` and stores it (`copyPrefix_succ`).

`solcore_to_array S, Base at coll, t using enc, td, baseMember, M as L` gives the laws at a
base collection `coll` whose slices are `S` (`solcore_slices`), whose lookup by `uint256` is the
prepared body `Base` with evidence `baseMember`, and elements of type `t` held as `enc w`, with
`t`'s `Typedef<word>` evidence `td` and lane M's memory array of `t` tagged `M`
(`solcore_memory_array M`). The base's element is a premise in any state with the same call, as
a calldata read is; a memory base's read grows memory and is not covered. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary storageRef bound_of_at getElem_of_at set_at read_set write_set)
open UnitABI (grow storeAt)

/-! The state after `k` rounds, and what its memory holds. -/

/-- The first `k` element writes of a copy of `xs` into the array at `ptr`, in order. -/
def copyPrefix (s : Evm.State) (ptr : Word) (xs : List Word) (k : Nat) : Evm.State :=
  (List.range k).foldl (fun s i => storeAt s (ptr.val + 32 + 32 * i) (xs.getD i Word.zero)) s

theorem copyPrefix_succ (s : Evm.State) (ptr : Word) (xs : List Word) (k : Nat) :
    copyPrefix s ptr xs (k + 1)
      = storeAt (copyPrefix s ptr xs k) (ptr.val + 32 + 32 * k) (xs.getD k Word.zero) := by
  simp [copyPrefix, List.range_succ, List.foldl_append]

/-- Memory holds an array of length `n` at `ptr` whose first `ys.length` elements are `ys`; the
rest are not known. At `ys.length = n` it is `HoldsWords`. -/
structure HoldsPrefix (mem : Nat → Evm.Byte) (ptr : Word) (n : Nat) (ys : List Word) : Prop where
  length : Evm.readWord mem ptr.val = Word.ofNatModulo n
  elements : ∀ i (lt : i < ys.length), Evm.readWord mem (ptr.val + 32 + 32 * i) = ys[i]
  fits : ptr.val + 32 * (1 + n) ≤ wordModulus
  within : ys.length ≤ n

theorem HoldsPrefix.full {mem ptr n ys} (holds : HoldsPrefix mem ptr n ys) (all : ys.length = n) :
    HoldsWords mem ptr ys :=
  ⟨all ▸ holds.length, holds.elements, all ▸ holds.fits⟩

/-- Writing the next element extends the known prefix by one. -/
theorem HoldsPrefix.next {mem ptr n ys} (holds : HoldsPrefix mem ptr n ys) (more : ys.length < n) (x : Word) :
    HoldsPrefix (Evm.writeWord mem (ptr.val + 32 + 32 * ys.length) x) ptr n (ys ++ [x]) := by
  have fits := holds.fits
  refine ⟨?_, ?_, fits, by simp; omega⟩
  · rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.length]
  · intro i lt
    simp only [List.length_append, List.length_singleton] at lt
    by_cases last : i = ys.length
    · subst last; simp
    · have lt' : i < ys.length := by omega
      rw [Evm.readWord_writeWord_disjoint _ _ _ _ (by omega), holds.elements i lt',
        List.getElem_append_left lt']

/-- After `k` rounds the memory holds `xs`'s first `k` words. -/
theorem copyPrefix_holds (s : Evm.State) (ptr : Word) (xs : List Word)
    (start : HoldsPrefix s.memory ptr xs.length []) :
    ∀ k, k ≤ xs.length → HoldsPrefix (copyPrefix s ptr xs k).memory ptr xs.length (xs.take k)
  | 0, _ => by simpa [copyPrefix] using start
  | k + 1, le => by
    have holds := copyPrefix_holds s ptr xs start k (by omega)
    have len : (xs.take k).length = k := by simp; omega
    have next := holds.next (by omega) (xs.getD k Word.zero)
    rw [len] at next
    have take : xs.take k ++ [xs.getD k Word.zero] = xs.take (k + 1) := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_getElem (by omega : k < xs.length)]
    rw [copyPrefix_succ, ← take]
    exact next

/-- `newArray(n)`'s state starts the copy: the length word `n` at the free pointer, no element
known yet, the array below `2^256`. -/
theorem newArray_holdsPrefix (n : Word) (s : Evm.State) (short : n < arrayLimit)
    (fits : AddFits (freePtr s) (arraySize n)) :
    HoldsPrefix (newArrayState true true n s).memory (freePtr s) n.val [] := by
  have size := arraySize_val n short
  have wrap : (freePtr s).val + (arraySize n).val < wordModulus := by
    have le : (freePtr s).val ≤ ((freePtr s).val + (arraySize n).val) % wordModulus := fits
    have := (arraySize n).isLt
    have := (freePtr s).isLt
    rcases Nat.lt_or_ge ((freePtr s).val + (arraySize n).val) wordModulus with lt | over
    · exact lt
    · rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)] at le
      omega
  refine ⟨?_, fun i lt => absurd lt (Nat.not_lt_zero _), by omega, Nat.zero_le _⟩
  simp only [newArrayState, if_true, storeAt, Evm.readWord_writeWord]
  exact (Fin.ext (Nat.mod_eq_of_lt n.isLt)).symm

/-- `toArray`'s final state holds the copied array at the free pointer. -/
theorem copyPrefix_newArray_holds (n : Word) (s : Evm.State) (xs : List Word) (count : xs.length = n.val)
    (short : n < arrayLimit) (fits : AddFits (freePtr s) (arraySize n)) :
    HoldsWords (copyPrefix (newArrayState true true n s) (freePtr s) xs n.val).memory (freePtr s) xs := by
  have start := newArray_holdsPrefix n s short fits
  rw [← count] at start ⊢
  have holds := copyPrefix_holds _ _ xs start xs.length (Nat.le_refl _)
  rw [List.take_length] at holds
  exact holds.full rfl

/-- A read inside memory's active extent leaves the state as it was. -/
theorem grow_within (s : Evm.State) (e : Nat) (within : (e + 31) / 32 * 32 ≤ s.memorySize) : grow s e = s := by
  simp only [grow, Evm.expandedSize, Nat.max_eq_left within]

theorem copyPrefix_memorySize_ge (s : Evm.State) (ptr : Word) (xs : List Word) :
    ∀ k, s.memorySize ≤ (copyPrefix s ptr xs k).memorySize
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [copyPrefix_succ]
    refine Nat.le_trans (copyPrefix_memorySize_ge s ptr xs k) ?_
    simp only [storeAt, Evm.expandedSize]; omega

/-- A round's read of the length word, inside the active extent from the start, leaves each
copy state as it was. -/
theorem copyPrefix_grow (s : Evm.State) (ptr : Word) (xs : List Word) (k : Nat)
    (extent : (ptr.val + 32 + 31) / 32 * 32 ≤ s.memorySize) :
    grow (copyPrefix s ptr xs k) (ptr.val + 32) = copyPrefix s ptr xs k :=
  grow_within _ _ (Nat.le_trans extent (copyPrefix_memorySize_ge _ _ _ k))

/-- Memory writes keep the call, so a calldata read reads the same in every round. -/
theorem copyPrefix_call (s : Evm.State) (ptr : Word) (xs : List Word) : ∀ k, (copyPrefix s ptr xs k).call = s.call
  | 0 => rfl
  | k + 1 => by rw [copyPrefix_succ, ← copyPrefix_call s ptr xs k]; rfl

/-- `newArray(n)`'s state when it succeeds, the length word last. -/
theorem newArrayState_ok (n : Word) (s : Evm.State) :
    newArrayState true true n s = storeAt (zeroedState true (arraySize n) s) (freePtr s).val n := by
  simp only [newArrayState, if_true]

theorem newArrayState_call (n : Word) (s : Evm.State) : (newArrayState true true n s).call = s.call := by
  simp only [newArrayState, zeroedState, zeroFill, storeAt, grow, if_true]; split <;> rfl

theorem newArrayState_extent (n : Word) (s : Evm.State) :
    ((freePtr s).val + 32 + 31) / 32 * 32 ≤ (newArrayState true true n s).memorySize := by
  simp only [newArrayState, if_true, storeAt, Evm.expandedSize]; omega

/-- A frame's local holding `v` at type `t`, as a loop's law reads it. -/
abbrev toArrayCell (t : TypeSystem.Ty) (v : Value) : Cell := ⟨t, some v, none⟩

/-! The command. -/

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)
private def memLaw (m : Ident) (what : String) : Ident :=
  mkIdentFrom m (Name.mkSimple ("mem" ++ what ++ m.getId.toString ++ "_law"))

syntax "solcore_to_array " ident ", " ident " at " term:max ", " term:max " using " term:max ", " term:max ", "
  term:max ", " ident " as " ident : command

elab_rules : command
  | `(solcore_to_array $S, $Base at $coll, $t using $enc, $td, $baseMember, $M as $L) => do
    let sliceTy ← `((TypeSystem.Ty.constructor (.declaration Sol.Std.std.arraySlice.id)).application $coll)
    let outTy ← `((TypeSystem.Ty.constructor (.declaration Sol.Std.std.memory.id)).application
      ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.DynArray.id)).application $t))
    let wordTy ← `(TypeSystem.Ty.constructor (.builtin .word))
    let memWrite ← `(implEvidence Sol.Std.std.«impl#CanWrite<memref($0),$0>».signature [$t] [$td])
    let panicked ← `(.error (.fault (.halted (.revert (panicBytes allocationCode)))))
    elabCommand (← `(solcore_prepare Sol.Std.std.toArray.definition as $L at [$coll, $t]
      with evidenceDictionary [$baseMember, $td]))
    elabCommand (← `(solcore_loop $L as $(part L `Loop)))
    elabCommand (← `(solcore_prepare Sol.Std.std.ridx.definition as $(part L `Ridx) at [$sliceTy, uintTy, $t]
      with evidenceDictionary [implEvidence Sol.Std.std.«impl#RValueIdxAccess<(arraySlice($0),$2),$1>».signature
        [$coll, $t, uintTy] [$baseMember, memTypedefUint]]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as $(part L `Assign)
      at [memrefTy $t, $t] with evidenceDictionary [$memWrite]))
    elabCommand (← `(solcore_prepare Sol.Std.std.assignRef.definition as $(part L `AssignRef) at [memrefTy $t, $t]
      with evidenceDictionary [implEvidence Sol.Std.std.«impl#Assign<$0,$1>».signature [memrefTy $t, $t] [$memWrite]]))
    -- `s[i]` is the base's element `start + i`.
    elabCommand (← `(theorem $(part L `Ridx.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start len i : Word) (h : Heap) (v : Value) (s : Evm.State) (inside : i < len)
        (get : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part Base `body) p) $(part Base `evidence)
          [.product base (uintValue (start.add i))]) ⟨cells,h.evm⟩ (.ok v) s) :
        CallOutcome (applyFunction p $(part L `Ridx.instantiation) $(part L `Ridx.evidence)
          [sliceValue $coll base start len, uintValue i]) h (.ok v) s := by
      have look (cells : List Cell) := $(part S `Lookup.law) ext base start len i ⟨cells, h.evm⟩ v s inside get
      solcore_run $(part L `Ridx):ident))
    -- `assignRef(ref, v)` stores `v`'s word at the reference.
    elabCommand (← `(theorem $(part L `AssignRef.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (a v : Word) (h : Heap) (room : a.val + 32 ≤ wordModulus) :
        CallOutcome (applyFunction p $(part L `AssignRef.instantiation) $(part L `AssignRef.evidence)
          [memRef $t a, $enc v]) h (.ok .unit) (storeAt h.evm a.val v) := by
      have w (cells : List Cell) := $(memLaw M "Write") ext a v ⟨cells, h.evm⟩ room
      have asg (cells : List Cell) : CallOutcome (invokeBody p ($(part L `Assign.body) p) $(part L `Assign.evidence)
          [memRef $t a, $enc v]) ⟨cells, h.evm⟩ (.ok .unit) (storeAt h.evm a.val v) := by
        solcore_run $(part L `Assign):ident
      solcore_run $(part L `AssignRef):ident))
    -- The loop, from any cells holding `s`, `out`, `len = n` and `i = 0`.
    elabCommand (← `(theorem $(part L `Loop.law) {p : Program} (ext : Sol.Std.program.Extends p)
        (cells : List Cell) (s : Evm.State) (l₀ l₁ l₂ l₃ l₄ : Nat)
        (t₀ t₂ t₃ t₄ : TypeSystem.Ty) (base : Value) (start n ptr : Word) (xs : List Word)
        (count : xs.length = n.val)
        (atS : cells[l₀]? = some (toArrayCell t₀ (sliceValue $coll base start n)))
        (atOut : cells[l₂]? = some (toArrayCell t₂ (memArray $t ptr)))
        (atLen : cells[l₃]? = some (toArrayCell t₃ (.word n)))
        (atI : cells[l₄]? = some (toArrayCell t₄ (.word Word.zero)))
        (ne₀ : l₄ ≠ l₀) (ne₂ : l₄ ≠ l₂) (ne₃ : l₄ ≠ l₃)
        (holds : HoldsPrefix s.memory ptr n.val []) (extent : (ptr.val + 32 + 31) / 32 * 32 ≤ s.memorySize)
        (get : ∀ (i : Word) (_lt : i.val < xs.length) (cells : List Cell) (s' : Evm.State), s'.call = s.call →
          CallOutcome (invokeBody p ($(part Base `body) p) $(part Base `evidence)
            [.product base (uintValue (start.add i))]) ⟨cells, s'⟩ (.ok ($enc xs[i.val])) s') :
        LoopOutcome ($(part L `Loop.run) p ($(part L `Loop.env) l₀ l₁ l₂ l₃ l₄)) ⟨cells, s⟩
          (cells.set l₄ (toArrayCell t₄ (.word n)))
          (.ok ($(part L `Loop.context) p, .fallthrough ($(part L `Loop.env) l₀ l₁ l₂ l₃ l₄)))
          (copyPrefix s ptr xs n.val) := by
      have b₀ := bound_of_at atS
      have b₂ := bound_of_at atOut
      have b₃ := bound_of_at atLen
      have b₄ := bound_of_at atI
      have g₀ := getElem_of_at atS
      have g₂ := getElem_of_at atOut
      have g₃ := getElem_of_at atLen
      have start' : HoldsPrefix s.memory ptr xs.length [] := count ▸ holds
      apply loopOutcome_of_append (by simp)
      -- `k` rounds are left at `i = n - k`; the state holds the first `i` elements.
      refine evalLoop_induction (cells.set l₄ (toArrayCell t₄ (.word n))) (copyPrefix s ptr xs n.val)
        (fun k h => ∃ i tail, i.val + k = n.val ∧
          h = ⟨cells.set l₄ (toArrayCell t₄ (.word i)) ++ tail, copyPrefix s ptr xs i.val⟩)
        ?round ?exit n.val _
        ⟨Word.zero, [], by change 0 + n.val = _; omega, by rw [List.append_nil, set_at atI]; rfl⟩
      case round =>
        rintro k _ ⟨i, tail, bound, heap⟩ again
        subst heap
        have less : i < n := by change i.val < n.val; omega
        have inXs : i.val < xs.length := by omega
        have fits := holds.fits
        have holdsK := copyPrefix_holds s ptr xs start' i.val (by omega)
        have word_n : Word.ofNatModulo n.val = n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
        have inside : i < Evm.readWord (copyPrefix s ptr xs i.val).memory ptr.val := by
          rw [holdsK.length, count, word_n]; exact less
        have room : ptr.val + 32 ≤ wordModulus := by omega
        have grown := copyPrefix_grow s ptr xs i.val extent
        have lidx (c : List Cell) := $(memLaw M "Lidx") ext ptr i ⟨c, copyPrefix s ptr xs i.val⟩ room
        simp only [inside, decide_true, indexResult, indexState, if_true, grown] at lidx
        have elem := elementAt_val ptr i n.val less fits
        have roomE : (elementAt ptr i).val + 32 ≤ wordModulus := by rw [elem]; omega
        have ridx (c : List Cell) := $(part L `Ridx.law) ext base start n i ⟨c, copyPrefix s ptr xs i.val⟩
          ($enc xs[i.val]) (copyPrefix s ptr xs i.val) less
          (fun c' => get i inXs c' _ (copyPrefix_call s ptr xs i.val))
        have succ : (i.add (Word.ofNatModulo 1)).val = i.val + 1 := by
          have small : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) n.isLt
          simp only [Word.add, Word.ofNatModulo, Fin.val_add]
          rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt small]
        have stored : storeAt (copyPrefix s ptr xs i.val) (elementAt ptr i).val xs[i.val]
            = copyPrefix s ptr xs (i.add (Word.ofNatModulo 1)).val := by
          rw [elem, succ, copyPrefix_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inXs, Option.getD_some]
        have asg (c : List Cell) := $(part L `AssignRef.law) ext (elementAt ptr i) xs[i.val]
          ⟨c, copyPrefix s ptr xs i.val⟩ roomE
        dsimp only at asg
        rw [stored] at asg
        have next : (i.add (Word.ofNatModulo 1)).val + k = n.val := by omega
        refine ⟨_, ?_, _, ?_, next, Eq.refl _⟩
        solcore_step $L:ident in p [less, toArrayCell, read_set, write_set, List.getElem?_set_ne,
          List.getElem?_set_self, List.set_set, atS, atOut, atLen, g₀, g₂, g₃, uint_constructed]
      case exit =>
        rintro _ ⟨i, tail, bound, heap⟩ again
        subst heap
        have done_ : ¬ i < n := by change ¬ i.val < n.val; omega
        have last : i = n := Fin.ext (by omega)
        subst last
        solcore_step $L:ident in p [done_, toArrayCell, read_set, List.getElem?_set_ne,
          List.getElem?_set_self, atS, atOut, atLen, g₀, g₂, g₃]))
    -- The body: the slice's length, `newArray`, the loop, the array.
    elabCommand (← `(/-- A slice of `n` elements whose element `i` the base reads as `xs[i]`,
in any state with the same call, copies into a new array at the free pointer. -/
      @[solcore_law] theorem $(part L `law) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start n : Word) (xs : List Word) (h : Heap)
        (count : xs.length = n.val) (calldata : h.evm.call.calldata.length < wordModulus)
        (short : n < arrayLimit) (fits : AddFits (freePtr h.evm) (arraySize n))
        (get : ∀ (i : Word) (_lt : i.val < xs.length) (cells : List Cell) (s : Evm.State), s.call = h.evm.call →
          CallOutcome (invokeBody p ($(part Base `body) p) $(part Base `evidence)
            [.product base (uintValue (start.add i))]) ⟨cells, s⟩ (.ok ($enc xs[i.val])) s) :
        CallOutcome (applyFunction p $(part L `instantiation) $(part L `evidence) [sliceValue $coll base start n]) h
          (.ok (memArray $t (freePtr h.evm)))
          (copyPrefix (newArrayState true true n h.evm) (freePtr h.evm) xs n.val) := by
      have new (cells : List Cell) := $(memLaw M "NewArray") ext n ⟨cells, h.evm⟩ calldata
      have ok' : decide (AddFits (freePtr h.evm) (arraySize n)) = true := decide_eq_true fits
      simp only [short, ok', decide_true, Bool.true_and, arrayResult, newArrayState, if_true] at new
      have holds := newArray_holdsPrefix n h.evm short fits
      have extent := newArrayState_extent n h.evm
      have call := newArrayState_call n h.evm
      rw [newArrayState_ok] at holds extent call ⊢
      solcore_run $L:ident [sliceValue]
      rw [$(part L `Loop.law) ext _ _ _ _ _ _ _ $sliceTy $outTy $wordTy $wordTy base start n (freePtr h.evm) xs count
        _ _ _ _ _ _ _ holds extent (fun i lt c s' same => get i lt c s' (same.trans call))]
      · solcore_step $L:ident in p [List.set]
      solcore_frame_facts))
    elabCommand (← `(/-- A slice too long for a memory array panics with `0x41` before the loop. -/
      @[solcore_law] theorem $(part L `long) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start n : Word) (h : Heap)
        (calldata : h.evm.call.calldata.length < wordModulus) (long : ¬ n < arrayLimit) :
        CallOutcome (applyFunction p $(part L `instantiation) $(part L `evidence) [sliceValue $coll base start n]) h
          $panicked (panicState allocationCode h.evm) := by
      have new (cells : List Cell) := $(memLaw M "NewArray") ext n ⟨cells, h.evm⟩ calldata
      simp only [long, decide_false, Bool.false_and, arrayResult, newArrayState] at new
      solcore_run $L:ident [sliceValue]))
    elabCommand (← `(/-- A slice whose array would wrap memory's end panics with `0x41` before the loop. -/
      @[solcore_law] theorem $(part L `wraps) {p : Program} (ext : Sol.Std.program.Extends p)
        (base : Value) (start n : Word) (h : Heap)
        (calldata : h.evm.call.calldata.length < wordModulus) (short : n < arrayLimit)
        (wraps : ¬ AddFits (freePtr h.evm) (arraySize n)) :
        CallOutcome (applyFunction p $(part L `instantiation) $(part L `evidence) [sliceValue $coll base start n]) h
          $panicked (panicState allocationCode (grow h.evm 96)) := by
      have new (cells : List Cell) := $(memLaw M "NewArray") ext n ⟨cells, h.evm⟩ calldata
      simp only [short, wraps, decide_true, decide_false, Bool.true_and, arrayResult, newArrayState, if_true] at new
      solcore_run $L:ident [sliceValue]))

/-! A slice of a calldata array of `uint256`. -/

solcore_to_array UintCalldataSlice, UintCalldata.Lookup at UintCalldata.decoderType, uintTy
  using uintValue, memTypedefUint,
    (implEvidence Sol.Std.std.«impl#RValueIdxAccess<(calldata(array($0)),$2),$1>».signature [uintTy, uintTy, uintTy]
      [UintElement.member, UintCalldata.elemMember, memTypedefUint]), Uint
  as UintCalldataToArray
end Solcore.Prove.StdLaws
