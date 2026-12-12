import StdProofs.StorageArrays
import StdProofs.StorageBytes
import StdProofs.Bytes32Storage
import StdProofs.Storage
import StdProofs.MemoryArrays
import StdProofs.Clear
import Solcore.Prove.Tactic.Loop

/-! The storage array bodies that loop over the elements: whole-array assignment
(`CanWrite<storage(array($0))>.write`, and `CanStore.store` and `StorageCopy<array($0)>.copySlot`,
which call it) and the assignment of a memory array to a storage array (`storeArrayLit`).

`a = b` copies `b` into `a`: nothing when they are the same array; else `a`'s length becomes `b`'s
(`setLength`, `resizeState`) and a `for` loop copies each element with the element's `copySlot`.
The loop is named by `solcore_loop` and has a law of its own, proved by `evalLoop_induction` as
`Clear.lean` does: from any cells holding the two arrays, the length and `i = 0`, it copies the
elements in order (`copyElems`). A read of the source after earlier writes reads what they wrote,
so no premise keeps the two arrays' data apart.

`solcore_storage_array_copy at T as N with S using C` proves the laws at an element `T` of one slot
whose `solcore_storage_array` laws are `N`'s, whose size package is `S` and whose `StorageCopy`
impl is `C`, with `C.copySlot`'s law registered as `sstore d (storage s)`. It runs below at word,
`uint256`, `address` and `bytes32`.

`xs = ys` with `ys` a memory array (`storeArrayLit`) sets `xs`'s length to `ys`'s length word, then
a loop reads element `i` of `ys` (`IndexAccess.get`) and writes it to element `i` of `xs`. Its loop
law carries that `ys`'s length word stays as it was, which holds since `ys` lies from 32 on and a
round writes memory only below 32 (`storageArrayElement`'s hash); `litElems` keeps the rounds in
order. `solcore_storage_array_lit at T as N with S using W, td` proves it at an element `T` whose
storage write impl is `W` and whose `Typedef<word>` evidence is `td`, from `MemoryArrays`' laws
of `T`; it runs below at `uint256`, `bytes32` and word. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open UnitABI (grow)
open Tactic (implEvidence evidenceDictionary bound_of_at getElem_of_at set_at read_set write_set)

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

/-- Store `n` words of the memory array at `src` into the storage array at `dst`, from index `i`:
each round hashes `dst`'s slot in memory (`storageArrayElement`), reads element `i` of `src`
(`IndexAccess.get`, which grows memory to the length word and to the element) and writes it. -/
def litElems (dst src : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | n + 1, i, s => litElems dst src n (i.add (Word.ofNatModulo 1))
      (Evm.sstore ((arrayData dst).add i) (Evm.readWord (hashWordMemory dst s).memory (src.val + 32 + 32 * i.val))
        (grow (grow (hashWordMemory dst s) (src.val + 32)) (src.val + 32 + 32 * i.val + 32)))

/-- `dst = [..]` from the memory array at `src`: `dst`'s length becomes `src`'s, then the words. -/
def arrayLitState (dst src : Word) (s : Evm.State) : Evm.State :=
  let n := Evm.readWord s.memory src.val
  litElems dst src n.val Word.zero (resizeState dst n (grow s (src.val + 32)))

/-- A frame's cell holding the memory array of `T` at `x`. -/
noncomputable abbrev memArrayCell (T : TypeSystem.Ty) (x : Word) : Cell :=
  ⟨(TypeSystem.Ty.constructor (.declaration Sol.Std.std.memory.id)).application
    ((TypeSystem.Ty.constructor (.declaration Sol.Std.std.DynArray.id)).application T),
   some (memArray T x), none⟩

/-- Hashing a slot in memory writes only below 32. -/
theorem readWord_hashed (d : Word) (s : Evm.State) (o : Nat) (above : 32 ≤ o) :
    Evm.readWord (hashWordMemory d s).memory o = Evm.readWord s.memory o :=
  Evm.readWord_writeWord_disjoint _ _ _ _ (.inr above)

/-- A round of `storeArrayLit`'s loop keeps memory from 32 on. -/
theorem readWord_litRound (d k v : Word) (s : Evm.State) (a b o : Nat) (above : 32 ≤ o) :
    Evm.readWord (Evm.sstore k v (grow (grow (hashWordMemory d s) a) b)).memory o = Evm.readWord s.memory o :=
  readWord_hashed d s o above

/-- `resizeState` keeps memory from 32 on. -/
theorem readWord_resized (d n : Word) (s : Evm.State) (o : Nat) (above : 32 ≤ o) :
    Evm.readWord (resizeState d n s).memory o = Evm.readWord s.memory o := by
  rw [memory_resizeState, readWord_hashed _ _ _ above]

private def child (label : Ident) (field : Name) : Ident := mkIdentFrom label (label.getId ++ field)

syntax "solcore_storage_array_copy " "at " term " as " ident " with " ident " using " ident : command

elab_rules : command
  | `(solcore_storage_array_copy at $T as $N with $S using $C) => do
    let T ← typeSyntax T
    let base := mkIdent ``Sol.Std.program
    let copyEv ← `(implEvidence $(child C `signature) [] [])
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
        implEvidence Sol.Std.std.«impl#CanWrite<storage(array($0)),storage(array($0))>».signature [$T] [$copyEv, $size]]))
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
          solcore_step $write in p [less, loopWordCell, arrayRefCell, read_set, write_set,
            List.getElem?_set_ne, List.getElem?_set_self, List.set_set, atL, atR, atN, gL, gR, gN]
        · rintro _ ⟨i, tail, s', bound, eq, target⟩ again
          subst eq
          have done_ : ¬ i < n := by change ¬ i.val < n.val; omega
          have same : i = n := Fin.ext (by omega)
          subst same
          rw [← target]
          solcore_step $write in p [copyElems, done_, loopWordCell, arrayRefCell, read_set,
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
          · solcore_step $write in p [List.set, arrayCopyState, same]
          solcore_frame_facts))
    for label in [store, copy] do
      elabCommand (← `(
        @[solcore_law] theorem $(child label `law) {p : Program} (ext : Program.Extends $base p)
            (d s : Word) (h : Heap) :
            CallOutcome (invokeBody p ($(child label `body) p) $(child label `evidence) $args) h (.ok .unit)
              (arrayCopyState d s h.evm) := by
          solcore_run $label:ident))

/-- `CopyWord.law` at the word type's constructor form, as `solcore_storage_array`'s laws state it
(`CopyWord.law` states it as `.word`). -/
@[solcore_law] theorem copyWordConstructor_law {p : Program} (ext : Sol.Std.program.Extends p) (d s : Word) (h : Heap) :
    CallOutcome (invokeBody p (CopyWord.body p) []
      [storedAt (TypeSystem.Ty.constructor (.builtin .word)) d, storedAt (TypeSystem.Ty.constructor (.builtin .word)) s]) h
      (.ok .unit) (Evm.sstore d (h.evm.storage s) h.evm) :=
  CopyWord.law ext d s h

syntax "solcore_storage_array_lit " "at " term " as " ident " with " ident " using " ident ", " term : command

elab_rules : command
  | `(solcore_storage_array_lit at $T as $N with $S using $W, $td) => do
    let T ← typeSyntax T
    let base := mkIdent ``Sol.Std.program
    let size ← `($(child S `layout).member)
    let lit := child N `Lit
    let loop := child N `LitLoop
    elabCommand (← `(solcore_prepare Sol.Std.std.storeArrayLit.definition as $lit in $base at [$T, $T]
      with evidenceDictionary [implEvidence $(child W `signature) [] [], $td, $size]))
    elabCommand (← `(solcore_loop $lit as $loop))
    elabCommand (← `(
      /-- The literal's loop, from any cells holding the storage array at `d`, the memory array at
      `src` of length `n` (from 32 on, within the word range) and `i = 0`: it stores the `n` words
      (`litElems`) and leaves `i = n`. -/
      theorem $(child loop `law) {p : Program} (ext : Program.Extends $base p) (cells : List Cell)
          (st : Evm.State) (l₀ l₁ l₂ l₃ : Nat) (d src n : Word)
          (atD : cells[l₀]? = some (arrayRefCell $T d)) (atS : cells[l₁]? = some (memArrayCell $T src))
          (atN : cells[l₂]? = some (loopWordCell n)) (atI : cells[l₃]? = some (loopWordCell Word.zero))
          (ne₀ : l₃ ≠ l₀) (ne₁ : l₃ ≠ l₁) (ne₂ : l₃ ≠ l₂)
          (above : 32 ≤ src.val) (len : Evm.readWord st.memory src.val = n)
          (fits : src.val + 32 * (1 + n.val) ≤ wordModulus) :
          LoopOutcome ($(child loop `run) p ($(child loop `env) l₀ l₁ l₂ l₃)) ⟨cells, st⟩
            (cells.set l₃ (loopWordCell n))
            (.ok ($(child loop `context) p, .fallthrough ($(child loop `env) l₀ l₁ l₂ l₃)))
            (litElems d src n.val Word.zero st) := by
        have b₀ := bound_of_at atD
        have b₁ := bound_of_at atS
        have b₂ := bound_of_at atN
        have b₃ := bound_of_at atI
        have gD := getElem_of_at atD
        have gS := getElem_of_at atS
        have gN := getElem_of_at atN
        apply loopOutcome_of_append (by simp)
        -- `k` rounds are left at `i`, the source's length word is still `n`, and the words those
        -- rounds store lead to the final state.
        refine evalLoop_induction (cells.set l₃ (loopWordCell n)) (litElems d src n.val Word.zero st)
          (fun k h => ∃ i tail s', i.val + k = n.val ∧ h = ⟨cells.set l₃ (loopWordCell i) ++ tail, s'⟩ ∧
            Evm.readWord s'.memory src.val = n ∧ litElems d src k i s' = litElems d src n.val Word.zero st)
          ?_ ?_ n.val _
          ⟨Word.zero, [], st, by change 0 + n.val = _; omega, by rw [List.append_nil, set_at atI], len, rfl⟩
        · rintro k _ ⟨i, tail, s', bound, eq, kept, target⟩ again
          subst eq
          have less : i < n := by change i.val < n.val; omega
          have next : (i.add (Word.ofNatModulo 1)).val + k = n.val := by
            have room : i.val + 1 < Core.wordModulus :=
              Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) n.isLt
            simp only [Word.add, Word.ofNatModulo, Fin.val_add]
            rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
            omega
          have hashed : Evm.readWord (hashWordMemory d s').memory src.val = n := by
            rw [readWord_hashed _ _ _ above, kept]
          have fits' : src.val + 32 * (1 + (Evm.readWord (hashWordMemory d s').memory src.val).val) ≤
              wordModulus := by rw [hashed]; exact fits
          refine ⟨_, ?_, _, ?_, _, next, rfl, ?_, target⟩
          · solcore_step $lit in p [less, hashed, fits', indexResult, indexState, uint_constructed,
              loopWordCell, arrayRefCell, memArrayCell, read_set, write_set,
              List.getElem?_set_ne, List.getElem?_set_self, List.set_set, atD, atS, atN, gD, gS, gN]
          · rw [readWord_litRound _ _ _ _ _ _ _ above, kept]
        · rintro _ ⟨i, tail, s', bound, eq, kept, target⟩ again
          subst eq
          have done_ : ¬ i < n := by change ¬ i.val < n.val; omega
          have same : i = n := Fin.ext (by omega)
          subst same
          rw [← target]
          solcore_step $lit in p [litElems, done_, loopWordCell, arrayRefCell, memArrayCell, read_set,
            List.getElem?_set_ne, List.getElem?_set_self, atD, atS, atN, gD, gS, gN]))
    elabCommand (← `(
      /-- `dst = [..]` from a memory array of `T` at `src` (from 32 on, within the word range):
      `arrayLitState`. -/
      @[solcore_law] theorem $(child lit `law) {p : Program} (ext : Program.Extends $base p)
          (d src : Word) (h : Heap) (above : 32 ≤ src.val)
          (fits : src.val + 32 * (1 + (Evm.readWord h.evm.memory src.val).val) ≤ wordModulus) :
          CallOutcome (applyFunction p $(child lit `instantiation) $(child lit `evidence)
            [storedAt (arrayType $T) d, memArray $T src]) h (.ok .unit) (arrayLitState d src h.evm) := by
        have room : src.val + 32 ≤ wordModulus := by omega
        have ld (h : Heap) := mload_law ext src h room
        have len := readWord_resized d (Evm.readWord h.evm.memory src.val) (grow h.evm (src.val + 32)) src.val above
        solcore_run $lit:ident [uint_constructed]
        rw [$(child loop `law) ext _ _ _ _ _ _ d src (Evm.readWord h.evm.memory src.val) _ _ _ _ _ _ _
          above len fits]
        · solcore_step $lit in p [List.set, arrayLitState]
        solcore_frame_facts))

set_option quotPrecheck false
local notation "bytes32Ty" => TypeSystem.Ty.constructor (.declaration Sol.Std.std.bytes32.id)

solcore_storage_array_copy at TypeSystem.Ty.constructor (.builtin .word) as ArrayWord with SizeWord
  using Sol.Std.std.«impl#StorageCopy<word>»
solcore_storage_array_copy at uintTy as ArrayUint with SizeUint using Sol.Std.std.«impl#StorageCopy<uint256>»
solcore_storage_array_copy at addressTy as ArrayAddress with SizeAddress using Sol.Std.std.«impl#StorageCopy<address>»
solcore_storage_array_copy at bytes32Ty as ArrayBytes32 with SizeBytes32 using Sol.Std.std.«impl#StorageCopy<bytes32>»
solcore_storage_array_lit at uintTy as ArrayUint with SizeUint
  using Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>», memTypedefUint
solcore_storage_array_lit at bytes32Ty as ArrayBytes32 with SizeBytes32
  using Sol.Std.std.«impl#CanWrite<storage(bytes32),bytes32>», memTypedefBytes32
solcore_storage_array_lit at TypeSystem.Ty.constructor (.builtin .word) as ArrayWord with SizeWord
  using Sol.Std.std.«impl#CanWrite<storage(word),word>», memTypedefWord
end Solcore.Prove.StdLaws
