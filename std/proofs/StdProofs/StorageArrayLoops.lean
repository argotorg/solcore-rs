import StdProofs.StorageArrays
import StdProofs.Bytes32Storage
import StdProofs.Clear
import Solcore.Prove.Tactic.Loop

/-! The storage array bodies that loop over the elements: whole-array assignment
(`CanWrite<storage(array($0))>.write`, and `CanStore.store` and `StorageCopy<array($0)>.copySlot`,
which call it).

`a = b` copies `b` into `a`: nothing when they are the same array; else `a`'s length becomes `b`'s
(`setLength`, `resizeState`) and a `for` loop copies each element with the element's `copySlot`.
The loop is named by `solcore_loop` and has a law of its own, proved by `evalLoop_induction` as
`Clear.lean` does: from any cells holding the two arrays, the length and `i = 0`, it copies the
elements in order (`copyElems`). A read of the source after earlier writes reads what they wrote,
so no premise keeps the two arrays' data apart.

`solcore_storage_array_copy at T as N with S using C` proves the laws at an element `T` of one slot
whose `solcore_storage_array` laws are `N`'s, whose size package is `S` and whose `StorageCopy`
impl is `C`, with `C.copySlot`'s law registered as `sstore d (storage s)`. It runs below at word,
`uint256`, `address` and `bytes32`. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary bound_of_at getElem_of_at set_at read_set write_set)

/-- Copy `n` one-slot elements of the array at `src` to the array at `dst`, from index `i`: each
round hashes `dst`'s slot, then `src`'s, in memory (`storageArrayElement`), and copies the source
element's word as the earlier rounds left it. -/
def copyElems (dst src : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | n + 1, i, s => copyElems dst src n (i.add (Word.ofNatModulo 1))
      (Evm.sstore ((arrayData dst).add i) (s.storage ((arrayData src).add i))
        (hashWordMemory src (hashWordMemory dst s)))

/-- `a = b` for storage arrays of one-slot elements, `a` at `dst` and `b` at `src`. -/
def arrayCopyState (dst src : Word) (s : Evm.State) : Evm.State :=
  if dst = src then s else copyElems dst src (s.storage src).val Word.zero (resizeState dst (s.storage src) s)

/-- A frame's cell holding a word. -/
abbrev loopWordCell (x : Word) : Cell := ⟨.word, some (.word x), none⟩
/-- A frame's cell holding the storage array of `T` at slot `x`. -/
noncomputable abbrev arrayRefCell (T : TypeSystem.Ty) (x : Word) : Cell :=
  ⟨(TypeSystem.Ty.constructor (.declaration Sol.Std.std.storage.id)).application
    ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.array.id)).application T),
   some (storedAt (arrayType T) x), none⟩

private def child (label : Ident) (field : Name) : Ident := mkIdentFrom label (label.getId ++ field)

syntax "solcore_storage_array_copy " "at " term " as " ident " with " ident " using " ident : command

elab_rules : command
  | `(solcore_storage_array_copy at $T as $N with $S using $C) => do
    let T ← typeSyntax T
    let base := mkIdent ``Sol.Std.program
    let copyEv ← `(discharge $(child C `signature) [] [])
    let size ← `($(child S `layout).member)
    let write := child N `Write
    let loop := child N `WriteLoop
    let store := child N `Store
    let copy := child N `CopySlot
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanWrite<storage(array($0)),storage(array($0))>».write.definition
      as $write in $base at [$T] with evidenceDictionary [$copyEv, $size]))
    elabCommand (← `(solcore_loop $write as $loop))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#CanStore<storage(array($0)),storage(array($0))>».store.definition
      as $store in $base at [$T] with evidenceDictionary [$copyEv, $size,
        discharge Sol.Std.std.«impl#CanWrite<storage(array($0)),storage(array($0))>».signature [$T] [$copyEv, $size]]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#StorageCopy<array($0)>».copySlot.definition
      as $copy in $base at [$T] with evidenceDictionary [$copyEv, $size]))
    elabCommand (← `(
      /-- The copy loop, from any cells holding the arrays at `d` and `s`, the length `n` and `i = 0`:
      it copies `n` elements (`copyElems`) and leaves `i = n`. -/
      theorem $(child loop `law) {p : Program} (ext : Program.Extends $base p) (cells : List Cell)
          (st : Evm.State) (l₀ l₁ l₂ l₃ l₄ l₅ : Nat) (d s n : Word)
          (atL : cells[l₀]? = some (arrayRefCell $T d)) (atR : cells[l₁]? = some (arrayRefCell $T s))
          (atN : cells[l₄]? = some (loopWordCell n)) (atI : cells[l₅]? = some (loopWordCell Word.zero))
          (ne₀ : l₅ ≠ l₀) (ne₁ : l₅ ≠ l₁) (ne₄ : l₅ ≠ l₄) :
          LoopOutcome ($(child loop `run) p ($(child loop `env) l₀ l₁ l₂ l₃ l₄ l₅)) ⟨cells, st⟩
            (cells.set l₅ (loopWordCell n))
            (.ok ($(child loop `context) p, .fallthrough ($(child loop `env) l₀ l₁ l₂ l₃ l₄ l₅)))
            (copyElems d s n.val Word.zero st) := by
        have b₀ := bound_of_at atL
        have b₁ := bound_of_at atR
        have b₄ := bound_of_at atN
        have b₅ := bound_of_at atI
        have gL := getElem_of_at atL
        have gR := getElem_of_at atR
        have gN := getElem_of_at atN
        apply loopOutcome_of_append (by simp)
        -- `k` rounds are left at `i`; the elements those rounds copy lead to the final state. (The
        -- rounds name their equations and `subst` them: an `rfl` pattern would be hygienic here.)
        refine evalLoop_induction (cells.set l₅ (loopWordCell n)) (copyElems d s n.val Word.zero st)
          (fun k h => ∃ i tail s', i.val + k = n.val ∧ h = ⟨cells.set l₅ (loopWordCell i) ++ tail, s'⟩ ∧
            copyElems d s k i s' = copyElems d s n.val Word.zero st)
          ?_ ?_ n.val _
          ⟨Word.zero, [], st, by change 0 + n.val = _; omega, by rw [List.append_nil, set_at atI], rfl⟩
        · rintro k _ ⟨i, tail, s', bound, eq, target⟩ again
          subst eq
          have less : i < n := by change i.val < n.val; omega
          have next : (i.add (Word.ofNatModulo 1)).val + k = n.val := by
            have room : i.val + 1 < Core.wordModulus :=
              Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) n.isLt
            simp only [Word.add, Word.ofNatModulo, Fin.val_add]
            rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
            omega
          refine ⟨_, ?_, _, ?_, _, next, rfl, target⟩
          solcore_step $write at p [less, loopWordCell, arrayRefCell, read_set, write_set,
            List.getElem?_set_ne, List.getElem?_set_self, List.set_set, atL, atR, atN, gL, gR, gN]
        · rintro _ ⟨i, tail, s', bound, eq, target⟩ again
          subst eq
          have done_ : ¬ i < n := by change ¬ i.val < n.val; omega
          have same : i = n := Fin.ext (by omega)
          subst same
          rw [← target]
          solcore_step $write at p [copyElems, done_, loopWordCell, arrayRefCell, read_set,
            List.getElem?_set_ne, List.getElem?_set_self, atL, atR, atN, gL, gR, gN]))
    let args ← `([storedAt (arrayType $T) d, storedAt (arrayType $T) s])
    elabCommand (← `(
      /-- `a = b`: `arrayCopyState`. -/
      @[solcore_law] theorem $(child write `law) {p : Program} (ext : Program.Extends $base p)
          (d s : Word) (h : Heap) :
          CallOutcome (invokeBody p ($(child write `body) p) $(child write `evidence) $args) h (.ok .unit)
            (arrayCopyState d s h.evm) := by
        by_cases same : d = s
        · subst same
          solcore_run $write:ident [arrayCopyState]
        · solcore_run $write:ident [same, uint_constructed]
          rw [$(child loop `law) ext _ _ _ _ _ _ _ _ d s (h.evm.storage s)]
          · solcore_step $write at p [List.set, arrayCopyState, same]
          solcore_frame_facts))
    for label in [store, copy] do
      elabCommand (← `(
        @[solcore_law] theorem $(child label `law) {p : Program} (ext : Program.Extends $base p)
            (d s : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(child label `body) p) $(child label `evidence) $args) h (.ok .unit)
              (arrayCopyState d s h.evm) := by
          solcore_run $label:ident))

/-- `copyWord_law` at the word type's constructor form, as `solcore_storage_array`'s laws state it
(`copyWord_law` states it as `.word`). -/
@[solcore_law] theorem copyWordConstructor_law {p : Program} (ext : Sol.Std.program.Extends p) (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyWord.body p) []
      [storedAt (TypeSystem.Ty.constructor (.builtin .word)) d, storedAt (TypeSystem.Ty.constructor (.builtin .word)) s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) :=
  copyWord_law ext d s h

set_option quotPrecheck false
local notation "bytes32Ty" => TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)

solcore_storage_array_copy at TypeSystem.Ty.constructor (.builtin .word) as ArrayWord with SizeWord
  using Sol.Std.std.«impl#StorageCopy<word>»
solcore_storage_array_copy at uintTy as ArrayUint with SizeUint using Sol.Std.std.«impl#StorageCopy<uint256>»
solcore_storage_array_copy at addressTy as ArrayAddress with SizeAddress using Sol.Std.std.«impl#StorageCopy<address>»
solcore_storage_array_copy at bytes32Ty as ArrayBytes32 with SizeBytes32 using Sol.Std.std.«impl#StorageCopy<bytes32>»
end Solcore.Prove.StdLaws
