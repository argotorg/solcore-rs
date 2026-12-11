import StdProofs.MemoryArrays
import StdProofs.Clear
import Solcore.Prove.Tactic.Loop

/-! `newNestedArray<t>(n)`: a new `memory(DynArray(memory(t)))` of `n` elements, each the pointer
`0x60` (the empty array). `newArrayP` allocates the array, zeroed, with its length word; a `for`
loop then writes `0x60` into each element.

The loop has a law of its own, proved by `evalLoop_induction` (as `Clear.lean`'s): from any cells
holding `loc = ptr`, `length = n` and `i = 0` at the frame's indices, it leaves the state
`nestedFill ptr n 0 s` and `i = n`. The body's law runs up to the loop, rewrites it by that law and
runs on. `solcore_memory_nested_array T at t` proves both at the type argument `t`; it runs at the
three element types std's array laws cover (`MemoryArrays.lean`): `memory(DynArray(uint256))`,
`memory(string)` and `memory(bytes)`. `nestedFill_all` says what the result holds: `n` words
`0x60`. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (storeAt)
open Tactic (bound_of_at getElem_of_at set_at read_set write_set)

/-- `k` rounds of `newNestedArray`'s loop from index `i`: the word `0x60` written into the elements
`i, i+1, …, i+k-1` of the array at `ptr`, in that order. -/
def nestedFill (ptr : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | k + 1, i, s => nestedFill ptr k (i.add (Word.ofNatModulo 1))
      (storeAt s (ptr.val + 32 + 32 * i.val) (Word.ofNatModulo 0x60))

/-- The rounds from `i` to the end replace the elements from `i` on by `0x60`. -/
theorem nestedFill_holds (ptr : Word) : ∀ (k : Nat) (i : Word) (s : Evm.State) (xs : List Word),
    HoldsWords s.memory ptr xs → i.val + k = xs.length →
    HoldsWords (nestedFill ptr k i s).memory ptr (xs.take i.val ++ List.replicate k (Word.ofNatModulo 0x60)) := by
  intro k
  induction k with
  | zero =>
    intro i s xs holds ends
    rw [List.take_of_length_le (by omega)]
    simpa [nestedFill] using holds
  | succ k more =>
    intro i s xs holds ends
    have lt : i.val < xs.length := by omega
    have fits := holds.fits
    have next : (i.add (Word.ofNatModulo 1)).val = i.val + 1 := by
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (by omega)]
    have written := more (i.add (Word.ofNatModulo 1)) (storeAt s (ptr.val + 32 + 32 * i.val) (Word.ofNatModulo 0x60))
      (xs.set i.val (Word.ofNatModulo 0x60)) (holds.write i.val lt _) (by rw [next, List.length_set]; omega)
    rw [next] at written
    have split : (xs.set i.val (Word.ofNatModulo 0x60)).take (i.val + 1) =
        xs.take i.val ++ [Word.ofNatModulo 0x60] := by
      rw [List.take_add_one, List.getElem?_set_self (by omega), List.take_set_of_le (by omega)]
      rfl
    rw [split, List.append_assoc] at written
    simpa [nestedFill, storeAt, List.replicate_succ] using written

/-- After all `n` rounds, the array at `ptr` of length `n` holds `n` words `0x60`. -/
theorem nestedFill_all (ptr n : Word) (s : Evm.State) (length : Evm.readWord s.memory ptr.val = n)
    (fits : ptr.val + 32 * (1 + n.val) ≤ wordModulus) :
    HoldsWords (nestedFill ptr n.val Word.zero s).memory ptr (List.replicate n.val (Word.ofNatModulo 0x60)) := by
  have whole : Word.ofNatModulo n.val = n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
  have zero : (Word.zero : Word).val = 0 := rfl
  -- Whatever words the elements hold before the loop, it replaces them all.
  let xs := List.ofFn (n := n.val) fun i => Evm.readWord s.memory (ptr.val + 32 + 32 * i.val)
  have holds : HoldsWords s.memory ptr xs := by
    refine ⟨?_, ?_, by simpa [xs] using fits⟩
    · simp [xs, length, whole]
    · intro i lt
      simp [xs]
  simpa [xs, zero] using nestedFill_holds ptr n.val Word.zero s xs holds (by simp [xs, zero])

private abbrev wordCell (x : Word) : Cell := ⟨.word, some (.word x), none⟩

/-- `solcore_memory_nested_array T at t` prepares `newNestedArray` at `t` as `MemNestedT`, names
its loop `MemNestedT.Loop`, and proves the loop's law `MemNestedT.Loop.law` and the body's law
`memNestedT_law`. `t` is written as the explicit type application the array laws use. -/
syntax "solcore_memory_nested_array " ident " at " term : command

elab_rules : command
  | `(solcore_memory_nested_array $tag:ident at $t) => do
    let body := mkIdentFrom tag (Name.mkSimple ("MemNested" ++ tag.getId.toString))
    let loop := mkIdentFrom tag (body.getId ++ `Loop)
    let loopLaw := mkIdentFrom tag (loop.getId ++ `law)
    let law := mkIdentFrom tag (Name.mkSimple ("memNested" ++ tag.getId.toString ++ "_law"))
    let part (x : Ident) (s : Name) := mkIdentFrom x (x.getId ++ s)
    elabCommand (← `(solcore_prepare Sol.Std.std.newNestedArray.definition as $body at [$t]))
    elabCommand (← `(solcore_loop $body:ident as $loop:ident))
    elabCommand (← `(
      /-- From cells holding `loc = ptr`, `length = n` and `i = 0` at the frame's indices, the loop
      writes `0x60` into the `n` elements of the array at `ptr` and leaves `i = n`. -/
      theorem $loopLaw {p : Program} (ext : Sol.Std.program.Extends p) (cells : List Cell) (s : Evm.State)
          (l₀ l₁ l₂ l₃ l₄ l₅ : Nat) (ptr n : Word) (fits : ptr.val + 32 * (1 + n.val) ≤ wordModulus)
          (atLoc : cells[l₃]? = some (wordCell ptr)) (atLen : cells[l₄]? = some (wordCell n))
          (atI : cells[l₅]? = some (wordCell Word.zero)) (ne₃ : l₅ ≠ l₃) (ne₄ : l₅ ≠ l₄) :
          LoopOutcome ($(part loop `run) p ($(part loop `env) l₀ l₁ l₂ l₃ l₄ l₅)) ⟨cells, s⟩
            (cells.set l₅ (wordCell n))
            (.ok ($(part loop `context) p, .fallthrough ($(part loop `env) l₀ l₁ l₂ l₃ l₄ l₅)))
            (nestedFill ptr n.val Word.zero s) := by
        have b₃ := bound_of_at atLoc
        have b₄ := bound_of_at atLen
        have b₅ := bound_of_at atI
        have g₃ := getElem_of_at atLoc
        have g₄ := getElem_of_at atLen
        apply loopOutcome_of_append (by simp)
        -- `k` rounds are left at `i`; the elements those rounds write lead to the final state.
        refine evalLoop_induction (cells.set l₅ (wordCell n)) (nestedFill ptr n.val Word.zero s)
          (fun k h => ∃ i tail s', i.val + k = n.val ∧ h = ⟨cells.set l₅ (wordCell i) ++ tail, s'⟩ ∧
            nestedFill ptr k i s' = nestedFill ptr n.val Word.zero s)
          ?round ?exit n.val _
          ⟨Word.zero, [], s, by change 0 + n.val = _; omega, by rw [List.append_nil, set_at atI], rfl⟩
        case round =>
          -- (`subst` rather than an `rfl` pattern: in a quotation `rfl` would be a fresh name.)
          rintro k _ ⟨i, tail, s', bound, heap, target⟩ again
          subst heap
          have less : i < n := by change i.val < n.val; omega
          have next : (i.add (Word.ofNatModulo 1)).val + k = n.val := by
            have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) n.isLt
            simp only [Word.add, Word.ofNatModulo, Fin.val_add]
            rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
            omega
          -- The element's address `loc + 32 + i * 32` does not wrap.
          have lt : i.val < n.val := less
          have w32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
          have mul : (i.mul (Word.ofNatModulo 32)).val = i.val * 32 := by
            show (i.val * (Word.ofNatModulo 32 : Word).val) % wordModulus = i.val * 32
            rw [w32]; exact Nat.mod_eq_of_lt (by omega)
          have plus := cursor_add_val ptr (Word.ofNatModulo 32) (by rw [w32]; omega)
          have addr : ((ptr.add (Word.ofNatModulo 32)).add (i.mul (Word.ofNatModulo 32))).val =
              ptr.val + 32 + 32 * i.val := by
            rw [cursor_add_val _ _ (by rw [plus, mul, w32]; omega), plus, mul, w32]; omega
          have room : ptr.val + 32 + 32 * i.val + 32 ≤ wordModulus := by omega
          have store (cells : List Cell) :=
            mstore_law ext ((ptr.add (Word.ofNatModulo 32)).add (i.mul (Word.ofNatModulo 32)))
              (Word.ofNatModulo 0x60) ⟨cells, s'⟩ (by rw [addr]; exact room)
          rw [addr] at store
          refine ⟨_, ?_, _, ?_, _, next, rfl, target⟩
          solcore_step $body:ident at p [less, wordCell, read_set, write_set, List.getElem?_set_ne,
            List.getElem?_set_self, List.set_set, atLoc, atLen, g₃, g₄, store]
        case exit =>
          rintro _ ⟨i, tail, s', bound, heap, target⟩ again
          subst heap
          have done_ : ¬ i < n := by change ¬ i.val < n.val; omega
          have last : i = n := Fin.ext (by omega)
          subst last
          rw [← target]
          solcore_step $body:ident at p [nestedFill, done_, wordCell, read_set, List.getElem?_set_ne,
            List.getElem?_set_self, atLoc, atLen, g₃, g₄]))
    elabCommand (← `(
      /-- `newNestedArray(n)`: `newArrayP`'s outcome, and when it allocated, `0x60` in every
      element. -/
      @[solcore_law] theorem $law {p : Program} (ext : Sol.Std.program.Extends p) (n : Word) (h : Heap)
          (calldata : h.evm.call.calldata.length < wordModulus) :
          let short := decide (n < arrayLimit)
          let fits := decide (AddFits (freePtr h.evm) (arraySize n))
          CallOutcome (applyFunction p $(part body `instantiation) [] [uintValue n]) h
            (arrayResult short fits (memArray (TypeSystem.Ty.application
              (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id)) $t)
              (freePtr h.evm)))
            (if short && fits then nestedFill (freePtr h.evm) n.val Word.zero (newArrayState true true n h.evm)
              else newArrayState short fits n h.evm) := by
        dsimp only
        by_cases short : n < arrayLimit
        · by_cases ok : AddFits (freePtr h.evm) (arraySize n)
          · have size := arraySize_val n short
            have fits : (freePtr h.evm).val + 32 * (1 + n.val) ≤ wordModulus := by
              have := (addFits_iff _ _).mp ok; omega
            solcore_run $body:ident [short, ok, arrayResult]
            rw [$loopLaw:ident ext _ _ _ _ _ _ _ _ (freePtr h.evm) n fits]
            · solcore_step $body:ident at p [List.set]
            solcore_frame_facts
          · solcore_run $body:ident [short, ok, arrayResult]
        · solcore_run $body:ident [short, arrayResult]))

solcore_memory_nested_array ArrayUint at (TypeSystem.Ty.application
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.DynArray.id)) uintTy)
solcore_memory_nested_array String at
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))
solcore_memory_nested_array Bytes at
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

end Solcore.Prove.StdLaws
