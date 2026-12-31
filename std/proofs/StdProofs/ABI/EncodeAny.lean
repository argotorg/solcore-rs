import StdProofs.ABI.Encoding
import StdProofs.ABI.Compose
import StdProofs.ABI.Pairs

/-! `abi_encode` at any encode node of `ABI/Encoding`: the buffer a method's result is returned in.

`abi_encode(x)` reads the free pointer `ret`, encodes `x` with its head at `start = ret + 32` and its
tail after the head (`encodeInto(x, start, 0, start + headSize)`), stores the length `tail - start`
at `ret` and the new free pointer `tail`, and returns `memory(ret)`.

`solcore_abi_encode_result E as L` prepares `abi_encode` at the node `E`'s type as `L` and states:

- `L.Val` and `L.value`: `E`'s values and their source values;
- `L.run x s`: the tail and the state after encoding `x` from `s`, and `L.fits x s`, the premise
  under which every write lands (the length word, and `E.fits` at `start`);
- `L.law`: `abi_encode`'s outcome, `memory(ret)` in `L.run`'s state;
- `L.bytes x s` and `L.final x s`: RETURN's output and state under `L.Space x s`. The storage of
  `L.final x s` is that of `s` (`L.storage_final`);
- `L.buffer`: the `BufferOutput` of `L.encoder` at `E.value x`, under `L.Space x s` (the free
  pointer above the scratch words, `L.fits`, and the output range below `2^256`).

For a static node, `L.words x` is the list of words written. With room for the length and those
words, `L.space_of_outputSpace` gives `L.Space`, `L.bytes_words` gives the words' bytes in order,
and `L.buffer_words` states the buffer in the form `solcore_entry` uses. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (storageRef evidenceDictionary)
open Solcore.Prove.Project.Entry (field)

local notation "w32" => Word.ofNatModulo 32
local notation "memBytes" => storageRef Sol.Std.std.memory.id (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

/-- The state RETURN of `n` bytes at `o` leaves when the range lies below `2^256`. (Named apart
from `frameOutput`: the kernel, unfolding `(frameOutput o n s).2`, would decide `n.val = 0` on a
symbolic `n`.) -/
def returnState (o n : Word) (s : Evm.State) : Evm.State :=
  if n.val = 0 then s else grow s (o.val + n.val)

/-- RETURN of `n` bytes at `o`: the bytes when the range lies below `2^256`. -/
theorem frameOutput_fits (o n : Word) (s : Evm.State) (fits : o.val + n.val ≤ wordModulus) :
    frameOutput o n s = (.output (Evm.readBytes s.memory o.val n.val), returnState o n s) := by
  unfold frameOutput returnState
  by_cases zero : n.val = 0
  · simp [zero]
  · simp [zero, fits]

/-- `abi_encode`'s tail and state, for a node's `run` at a value and its head width: the node
encodes at `start = ret + 32`. `abi_encode` stores `tail - start` at `ret`, then `tail` at 64. -/
def resultRun (run : Word → Word → Word → Evm.State → Word × Evm.State) (width : Word)
    (s : Evm.State) : Word × Evm.State :=
  let ret := freePtr s
  let start := ret.add w32
  let r := run start Word.zero (start.add width) (grow s 96)
  (r.1, storeAt (storeAt r.2 ret.val (r.1.sub start)) 64 r.1)

/-- The length written at `ret`: the tail less `start`. -/
def resultLength (run : Word → Word → Word → Evm.State → Word × Evm.State) (width : Word)
    (s : Evm.State) : Word :=
  (resultRun run width s).1.sub ((freePtr s).add w32)

/-- What RETURN of the buffer outputs under the bounds of `buffer_of_result`. -/
def resultBytes (run : Word → Word → Word → Evm.State → Word × Evm.State) (width : Word)
    (s : Evm.State) : Evm.Bytes :=
  Evm.readBytes (grow (resultRun run width s).2 ((freePtr s).val + 32)).memory
    ((freePtr s).add w32).val (resultLength run width s).val

/-- The state RETURN of the buffer leaves under the bounds of `buffer_of_result`. -/
def resultFinal (run : Word → Word → Word → Evm.State → Word × Evm.State) (width : Word)
    (s : Evm.State) : Evm.State :=
  returnState ((freePtr s).add w32) (resultLength run width s) (grow (resultRun run width s).2 ((freePtr s).val + 32))

theorem storage_returnState (o n : Word) (s : Evm.State) : (returnState o n s).storage = s.storage := by
  unfold returnState
  split
  · exact Eq.refl s.storage
  · exact storage_after_grow _ _

theorem storage_resultFinal (run : EncodeRun) (width : Word) (s : Evm.State)
    (keeps : ∀ base off tail t, (run base off tail t).2.storage = t.storage) :
    (resultFinal run width s).storage = s.storage := by
  unfold resultFinal
  rw [storage_returnState, storage_after_grow]
  unfold resultRun
  dsimp only
  rw [storage_storeAt, storage_storeAt, keeps, storage_after_grow]

/-- The tail less the start is the head width, even when the tail wraps to zero. -/
private theorem result_width (start width : Word) : ((start.add width).sub start).val = width.val := by
  change (wordModulus - start.val + ((start.val + width.val) % wordModulus)) % wordModulus = width.val
  have bound := start.isLt
  rw [Nat.add_mod_mod, show wordModulus - start.val + (start.val + width.val) = wordModulus + width.val by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt width.isLt]

/-- Storing the length and the new free pointer leaves the payload readable. For zero bytes
even the start of the payload may wrap. -/
private theorem read_result_payload (s : Evm.State) (ptr start len tail : Word) (n : Nat)
    (above : 96 ≤ ptr.val) (addr : ptr.add w32 = start) (room : ptr.val + 32 + n ≤ wordModulus) :
    Evm.readBytes (grow (storeAt (storeAt s ptr.val len) 64 tail) (ptr.val + 32)).memory start.val n =
      Evm.readBytes s.memory start.val n := by
  by_cases empty : n = 0
  · subst n
    exact (Evm.readBytes_zero _ _).trans (Evm.readBytes_zero _ _).symm
  have pos : start.val = ptr.val + 32 := by
    rw [← addr]
    change (ptr.val + 32) % wordModulus = ptr.val + 32
    exact Nat.mod_eq_of_lt (by omega)
  change Evm.readBytes (Evm.writeWord (Evm.writeWord s.memory ptr.val len) 64 tail) start.val n = _
  rw [Evm.readBytes_writeWord_disjoint _ _ _ _ _ (.inr (by omega)),
    Evm.readBytes_writeWord_disjoint _ _ _ _ _ (.inr (by omega))]

/-- At offset zero a static node fits, keeps the tail, and its head reads back as its words.
(Stated over a variable base and proved by rewriting: where the base is built from the free pointer,
the kernel, comparing `base.val + Word.zero.val` with `base.val` by unfolding, went into the
pointer's memory read.) -/
private theorem WritesWords.head {run : EncodeRun} {fits : EncodeFits} {ws : List Word}
    (writes : WritesWords run fits ws) (base tail : Word) (s : Evm.State)
    (small : 32 * ws.length < wordModulus) (room : base.val + 32 * ws.length ≤ wordModulus) :
    fits base Word.zero tail s ∧ (run base Word.zero tail s).1 = tail ∧
      Evm.readBytes (run base Word.zero tail s).2.memory base.val (32 * ws.length) =
        ws.flatMap Evm.wordBytes := by
  have zero : Word.zero.val = 0 := rfl
  obtain ⟨fit, kept, read⟩ := writes base Word.zero tail s
    (by rw [zero, Nat.zero_add]; exact small) (by rw [zero, Nat.add_zero]; exact room)
  have payload := read base.val 0 (by rw [zero])
  rw [Nat.zero_add, Evm.readBytes_zero, List.nil_append] at payload
  exact ⟨fit, kept, payload⟩

/-- A static node fits in the length word and its head. RETURN reads the head's words in order. -/
theorem WritesWords.result {run : EncodeRun} {fits : EncodeFits} {ws : List Word}
    (writes : WritesWords run fits ws) (width : Word) (size : width.val = 32 * ws.length)
    (s : Evm.State) (space : OutputSpace (32 + 32 * ws.length) s) :
    (96 ≤ (freePtr s).val ∧
      ((freePtr s).val + 32 ≤ wordModulus ∧
        fits ((freePtr s).add w32) Word.zero (((freePtr s).add w32).add width) (grow s 96)) ∧
      ((freePtr s).add w32).val + (resultLength run width s).val ≤ wordModulus) ∧
    resultBytes run width s = ws.flatMap Evm.wordBytes := by
  obtain ⟨above, room⟩ := space
  unfold resultBytes resultLength resultRun
  dsimp only
  generalize freePtr s = p at above room ⊢
  have bound : (p.add w32).val ≤ p.val + 32 := Nat.mod_le (p.val + 32) wordModulus
  generalize addr : p.add w32 = start at bound ⊢
  have total : p.val + 32 + 32 * ws.length ≤ wordModulus := by omega
  have header : p.val + 32 ≤ wordModulus := by omega
  have out : start.val + 32 * ws.length ≤ wordModulus := by omega
  obtain ⟨fit, tail, payload⟩ := writes.head start (start.add width) (grow s 96) (by omega) out
  have len : ((run start Word.zero (start.add width) (grow s 96)).1.sub start).val = 32 * ws.length := by
    rw [tail, result_width, size]
  rw [len]
  refine ⟨⟨above, ⟨header, fit⟩, out⟩, ?_⟩
  rw [read_result_payload _ p start _ _ _ above addr total]
  exact payload

/-- The left-associated concatenation in an entry statement, starting with the first word. -/
def encodedWords : List Word → Evm.Bytes
  | [] => []
  | w :: ws => ws.foldl (fun bs v => bs ++ Evm.wordBytes v) (Evm.wordBytes w)

theorem encodedWords_eq (ws : List Word) : encodedWords ws = ws.flatMap Evm.wordBytes := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    rw [encodedWords, List.flatMap_cons]
    generalize Evm.wordBytes w = bs
    induction ws generalizing bs with
    | nil => rw [List.foldl_nil, List.flatMap_nil, List.append_nil]
    | cons v vs ih => rw [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

/-- The length word at `ret` survives the free-pointer store at 64. (By rewriting: the kernel,
checking an instance of a lemma over `storeAt`, went down `Word.sub`'s arithmetic.) -/
theorem resultRun_lengthWord (run : Word → Word → Word → Evm.State → Word × Evm.State) (width : Word)
    (s : Evm.State) (above : 96 ≤ (freePtr s).val) :
    Evm.readWord (resultRun run width s).2.memory (freePtr s).val = resultLength run width s := by
  unfold resultLength resultRun
  change Evm.readWord (Evm.writeWord (Evm.writeWord _ _ _) 64 _) _ = _
  rw [Evm.readWord_writeWord_disjoint _ _ _ _ (.inr above), Evm.readWord_writeWord]

/-- The buffer `abi_encode` returns, from its law. -/
theorem buffer_of_result {encode : Value → EvalM Value} {v : Value}
    {run : Word → Word → Word → Evm.State → Word × Evm.State} {width : Word} {s : Evm.State}
    (law : ∀ cells, CallOutcome (encode v) ⟨cells, s⟩ (.ok (memBytes (freePtr s))) (resultRun run width s).2)
    (above : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 32 ≤ wordModulus)
    (out : ((freePtr s).add w32).val + (resultLength run width s).val ≤ wordModulus) :
    BufferOutput encode v s (resultBytes run width s) (resultFinal run width s) := by
  refine ⟨freePtr s, (resultRun run width s).2, law, room, ?_⟩
  rw [resultRun_lengthWord _ _ _ above, frameOutput_fits _ _ _ out]
  rfl

elab "solcore_abi_encode_result " enc:ident " as " label:ident : command => do
  let E := enc
  elabCommand (← `(solcore_prepare Sol.Std.std.abi_encode.definition as $label at [$(field E `type)]
    with evidenceDictionary [$(field E `attrs), $(field E `member)]))
  elabCommand (← `(abbrev $(field label `Val) : Type := $(field E `Val)))
  elabCommand (← `(noncomputable abbrev $(field label `value) : $(field E `Val) → Value := $(field E `value)))
  elabCommand (← `(noncomputable def $(field label `encoder) (p : Program) (v : Value) : EvalM Value :=
    applyFunction p $(field label `instantiation) $(field label `evidence) [v]))
  elabCommand (← `(def $(field label `run) (x : $(field E `Val)) (s : Evm.State) : Word × Evm.State :=
    resultRun ($(field E `run) x) $(field E `width) s))
  elabCommand (← `(def $(field label `fits) (x : $(field E `Val)) (s : Evm.State) : Prop :=
    (freePtr s).val + 32 ≤ wordModulus ∧
      $(field E `fits) x ((freePtr s).add (Word.ofNatModulo 32)) Word.zero (((freePtr s).add (Word.ofNatModulo 32)).add $(field E `width)) (grow s 96)))
  elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(field E `Val)) (h : Heap) (fits : $(field label `fits) x h.evm) :
      CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence) [$(field E `value) x]) h
        (.ok (storageRef Sol.Std.std.memory.id
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)) (freePtr h.evm)))
        ($(field label `run) x h.evm).2 := by
    obtain ⟨fl, fe⟩ := fits
    have inner (cells : List Cell) := $(field E `law) ext x ((freePtr h.evm).add (Word.ofNatModulo 32)) Word.zero
      (((freePtr h.evm).add (Word.ofNatModulo 32)).add $(field E `width)) ⟨cells, grow h.evm 96⟩ fe
    have store (h' : Heap) (v : Word) := mstore_law ext (freePtr h.evm) v h' fl
    solcore_run $label:ident [storageRef, $(field label `run):ident, resultRun]))
  -- RETURN's bytes and state under the generated `Space` premise.
  elabCommand (← `(def $(field label `length) (x : $(field E `Val)) (s : Evm.State) : Word :=
    resultLength ($(field E `run) x) $(field E `width) s))
  elabCommand (← `(def $(field label `bytes) (x : $(field E `Val)) (s : Evm.State) : Evm.Bytes :=
    resultBytes ($(field E `run) x) $(field E `width) s))
  elabCommand (← `(def $(field label `final) (x : $(field E `Val)) (s : Evm.State) : Evm.State :=
    resultFinal ($(field E `run) x) $(field E `width) s))
  elabCommand (← `(theorem $(field label `storage_final) (x : $(field E `Val)) (s : Evm.State) :
      ($(field label `final) x s).storage = s.storage :=
    storage_resultFinal ($(field E `run) x) $(field E `width) s ($(field E `storage) x)))
  elabCommand (← `(def $(field label `Space) (x : $(field E `Val)) (s : Evm.State) : Prop :=
    96 ≤ (freePtr s).val ∧ $(field label `fits) x s ∧
      ((freePtr s).add (Word.ofNatModulo 32)).val + ($(field label `length) x s).val ≤ wordModulus))
  elabCommand (← `(theorem $(field label `buffer) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(field E `Val)) (s : Evm.State) (space : $(field label `Space) x s) :
      BufferOutput ($(field label `encoder) p) ($(field E `value) x) s
        ($(field label `bytes) x s) ($(field label `final) x s) :=
    buffer_of_result (fun cells => $(field label `law) ext x ⟨cells, s⟩ space.2.1) space.1 space.2.1.1 space.2.2))
  if ← staticNode E then
    elabCommand (← `(abbrev $(field label `words) := $(field E `words)))
    elabCommand (← `(theorem $(field label `space_of_outputSpace) (x : $(field E `Val)) (s : Evm.State)
        (room : OutputSpace (32 + 32 * ($(field label `words) x).length) s) : $(field label `Space) x s :=
      (WritesWords.result ($(field E `writes) x) $(field E `width) rfl s room).1))
    elabCommand (← `(theorem $(field label `bytes_words) (x : $(field E `Val)) (s : Evm.State)
        (room : OutputSpace (32 + 32 * ($(field label `words) x).length) s) :
        $(field label `bytes) x s = ($(field label `words) x).flatMap Evm.wordBytes :=
      (WritesWords.result ($(field E `writes) x) $(field E `width) rfl s room).2))
    elabCommand (← `(theorem $(field label `buffer_words) {p : Program} (ext : Sol.Std.program.Extends p)
        (x : $(field E `Val)) (s : Evm.State) (room : OutputSpace (32 + 32 * ($(field label `words) x).length) s) :
        BufferOutput ($(field label `encoder) p) ($(field E `value) x) s
          (encodedWords ($(field label `words) x)) ($(field label `final) x s) := by
      rw [encodedWords_eq, ← $(field label `bytes_words) x s room]
      exact $(field label `buffer) ext x s ($(field label `space_of_outputSpace) x s room)))

end Solcore.Prove.StdLaws
