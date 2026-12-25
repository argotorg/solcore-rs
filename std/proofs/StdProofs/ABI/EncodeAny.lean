import StdProofs.ABI.Encoding
import StdProofs.ABI.Compose

/-! `abi_encode` at any encode node of `ABI/Encoding`: the buffer a method's result is returned in.

`abi_encode(x)` reads the free pointer `ret`, encodes `x` with its head at `start = ret + 32` and its
tail after the head (`encodeInto(x, start, 0, start + headSize)`), stores the length `tail - start`
at `ret` and the new free pointer `tail`, and returns `memory(ret)`.

`solcore_abi_encode_result E as L` prepares `abi_encode` at the node `E`'s type as `L` and states:

- `L.Val` and `L.value`: `E`'s values and their source values;
- `L.run x s`: the tail and the state after encoding `x` from `s`, and `L.fits x s`, the premise
  under which every write lands (the length word, and `E.fits` at `start`);
- `L.law`: `abi_encode`'s outcome, `memory(ret)` in `L.run`'s state;
- `L.bytes x s` and `L.final x s`: RETURN's output and state under `L.Space x s`;
- `L.buffer`: the `BufferOutput` of `L.encoder` at `E.value x`, under `L.Space x s` (the free
  pointer above the scratch words, `L.fits`, and the output range below `2^256`).

`Entry/Codec` uses it for a row whose result is not one word. -/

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
  elabCommand (← `(def $(field label `Space) (x : $(field E `Val)) (s : Evm.State) : Prop :=
    96 ≤ (freePtr s).val ∧ $(field label `fits) x s ∧
      ((freePtr s).add (Word.ofNatModulo 32)).val + ($(field label `length) x s).val ≤ wordModulus))
  elabCommand (← `(theorem $(field label `buffer) {p : Program} (ext : Sol.Std.program.Extends p)
      (x : $(field E `Val)) (s : Evm.State) (space : $(field label `Space) x s) :
      BufferOutput ($(field label `encoder) p) ($(field E `value) x) s
        ($(field label `bytes) x s) ($(field label `final) x s) :=
    buffer_of_result (fun cells => $(field label `law) ext x ⟨cells, s⟩ space.2.1) space.1 space.2.1.1 space.2.2))

end Solcore.Prove.StdLaws
