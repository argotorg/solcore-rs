import Solcore.SourceSemantics.Dynamic.Typing
import Solcore.Evm.StringMemory

/-! The graphs of the seven source string primitives share one executable meaning.
Only the EVM memory operations can change the heap. -/

set_option autoImplicit false
namespace Solcore.SourceSemantics.Dynamic.StringPrim
open Frontend.SourceInference TypeSystem
open Solcore.Core (Word)
open Solcore.Evm.StringMemory (allocWord revertBytes?)

-- Keep symbolic memory reads and Keccak opaque during elaboration of the graphs.
attribute [local irreducible] Evm.StringMemory.allocWord Evm.StringMemory.revertBytes? Evm.hashBytes

/-- The two kinds of primitive outcome carry the complete terminal heap. -/
inductive Result where
  | value (v : Value) (heap : Heap)
  | fault (reason : SemanticFault) (heap : Heap)

private def allocationResult (h : Heap) : Evm.Result → Option Result
  | .next (some p) t => some (.value (.word p) {h with evm := t})
  | .halt why t => some (.fault (.halted why) {h with evm := t})
  | _ => none

private def revertResult (h : Heap) : Option Evm.Result → Option Result
  | some (.halt why t) => some (.fault (.halted why) {h with evm := t})
  | _ => none

def run? (op : StringPrim) (args : List Value) (h : Heap) : Option Result :=
  match op with
  | .literal bs => match args with
    | [] => some (.value (.string bs) h)
    | _ => none
  | .concat => match args with
    | [.string a, .string b] => some (.value (.string (a ++ b)) h)
    | _ => none
  | .length => match args with
    | [.string bs] => some (.value (.word (Word.ofNatModulo bs.length)) h)
    | _ => none
  | .keccak => match args with
    | [.string bs] => some (.value (.word (Evm.hashBytes bs)) h)
    | _ => none
  | .keccakWord => match args with
    | [.word w] => some (.value (.word (Evm.hashBytes (Evm.wordBytes w))) h)
    | _ => none
  | .allocWord => match args with
    | [.string bs] => allocationResult h (allocWord bs h.evm)
    | _ => none
  | .revert => match args with
    | [.string bs] => revertResult h (revertBytes? bs h.evm)
    | _ => none

abbrev Applies (op : StringPrim) (args : List Value) (h : Heap) (v : Value) (k : Heap) : Prop :=
  run? op args h = some (.value v k)

abbrev Halts (op : StringPrim) (args : List Value) (h : Heap) (r : SemanticFault) (k : Heap) : Prop :=
  run? op args h = some (.fault r k)

theorem Applies.functional {op args h v k v' k'} (a : Applies op args h v k)
    (b : Applies op args h v' k') : v = v' ∧ k = k' := by
  cases a.symm.trans b
  exact ⟨rfl, rfl⟩

theorem Halts.functional {op args h r k r' k'} (a : Halts op args h r k)
    (b : Halts op args h r' k') : r = r' ∧ k = k' := by
  cases a.symm.trans b
  exact ⟨rfl, rfl⟩

theorem Applies.not_halts {op args h v k r k'} (a : Applies op args h v k)
    (b : Halts op args h r k') : False := by cases a.symm.trans b

private inductive ScalarAt : Ty → Value → Prop where
  | string (bs : Evm.Bytes) : ScalarAt .string (.string bs)
  | word (w : Word) : ScalarAt .word (.word w)

private theorem ScalarAt.typed {ty : Ty} {v : Value} (scalar : ScalarAt ty v) (c : Context) (h : Heap) :
    ValueHasType c h v ty := by
  cases scalar with
  | string bs => exact .string bs
  | word w => exact .word w

private theorem ScalarAt.result_cases {ty : Ty} {v : Value} (scalar : ScalarAt ty v) :
    (∃ bs, v = .string bs) ∨ (∃ w, v = .word w) := by
  cases scalar with
  | string bs => exact .inl ⟨bs, rfl⟩
  | word w => exact .inr ⟨w, rfl⟩

private def Framed (ty : Ty) (h : Heap) : Option Result → Prop
  | some (.value v k) => ScalarAt ty v ∧ k.cells = h.cells
  | some (.fault _ k) => k.cells = h.cells
  | none => True

private theorem allocation_framed (h : Heap) (step : Evm.Result) :
    Framed .word h (allocationResult h step) := by
  unfold allocationResult
  split <;> first | exact ⟨.word _, rfl⟩ | rfl | trivial

private theorem revert_framed (h : Heap) (step : Option Evm.Result) :
    Framed .unit h (revertResult h step) := by
  unfold revertResult
  split <;> first | rfl | trivial

private theorem run_framed (op : StringPrim) (args : List Value) (h : Heap) :
    Framed op.result h (run? op args h) := by
  cases op with
  | literal | concat =>
    simp only [run?]
    split <;> first | exact ⟨.string _, rfl⟩ | trivial
  | length | keccak | keccakWord =>
    simp only [run?]
    split <;> first | exact ⟨.word _, rfl⟩ | trivial
  | allocWord =>
    simp only [run?]
    split <;> first | exact allocation_framed _ _ | trivial
  | revert =>
    simp only [run?]
    split <;> first | exact revert_framed _ _ | trivial

private theorem success_shape {op args h v k} (a : Applies op args h v k) :
    ScalarAt op.result v ∧ k.cells = h.cells := by
  have framed := run_framed op args h
  rw [a] at framed
  exact framed

theorem Applies.cells_eq {op args h v k} (a : Applies op args h v k) : k.cells = h.cells :=
  (success_shape a).2

theorem Applies.heap_eq {op args h v k} (a : Applies op args h v k) : k = {h with evm := k.evm} := by
  have cells := a.cells_eq
  cases k
  cases h
  cases cells
  rfl

theorem Applies.result_cases {op args h v k} (a : Applies op args h v k) :
    (∃ bs, v = .string bs) ∨ (∃ w, v = .word w) := (success_shape a).1.result_cases

theorem Applies.metadata_extends {op args h v k} (a : Applies op args h v k) :
    HeapMetadataExtend h k := by
  rw [a.heap_eq]
  exact HeapMetadataExtend.with_evm h _

theorem Applies.typed {op args h v k} (a : Applies op args h v k) (c : Context) :
    ValueHasType c k v op.result := (success_shape a).1.typed c k

theorem Halts.cells_eq {op args h r k} (a : Halts op args h r k) : k.cells = h.cells := by
  have framed := run_framed op args h
  rw [a] at framed
  exact framed

theorem literal_applies (bs : Evm.Bytes) (h : Heap) :
    Applies (.literal bs) [] h (.string bs) h := rfl

theorem concat_applies (a b : Evm.Bytes) (h : Heap) :
    Applies .concat [.string a, .string b] h (.string (a ++ b)) h := rfl

theorem length_applies (bs : Evm.Bytes) (h : Heap) :
    Applies .length [.string bs] h (.word (Word.ofNatModulo bs.length)) h := rfl

theorem keccak_applies (bs : Evm.Bytes) (h : Heap) :
    Applies .keccak [.string bs] h (.word (Evm.hashBytes bs)) h := rfl

theorem keccakWord_applies (w : Word) (h : Heap) :
    Applies .keccakWord [.word w] h (.word (Evm.hashBytes (Evm.wordBytes w))) h := rfl

theorem allocWord_applies {bs : Evm.Bytes} {h : Heap} {p : Word} {t : Evm.State}
    (done : allocWord bs h.evm = .next (some p) t) :
    Applies .allocWord [.string bs] h (.word p) {h with evm := t} := by
  change allocationResult h (allocWord bs h.evm) = _
  rw [done]
  rfl

theorem allocWord_halts {bs : Evm.Bytes} {h : Heap} {why : Evm.Halt} {t : Evm.State}
    (halt : allocWord bs h.evm = .halt why t) :
    Halts .allocWord [.string bs] h (.halted why) {h with evm := t} := by
  change allocationResult h (allocWord bs h.evm) = _
  rw [halt]
  rfl

theorem revert_halts {bs : Evm.Bytes} {h : Heap} {t : Evm.State}
    (done : revertBytes? bs h.evm = some (.halt (.revert bs) t)) :
    Halts .revert [.string bs] h (.halted (.revert bs)) {h with evm := t} := by
  change revertResult h (revertBytes? bs h.evm) = _
  rw [done]
  rfl

theorem revert_too_long {bs : Evm.Bytes} (long : 32 < bs.length) (h : Heap) :
    run? .revert [.string bs] h = none := by
  change revertResult h (revertBytes? bs h.evm) = _
  rw [revertBytes?, if_neg (Nat.not_le_of_lt long)]
  rfl

theorem revertFault (bs : Evm.Bytes) (h : Heap) (representable : bs.length < Core.wordModulus)
    (short : bs.length ≤ 32) :
    ∃ k, Halts .revert [.string bs] h (.halted (.revert bs)) k ∧ k.cells = h.cells := by
  obtain ⟨t, done, _⟩ := Evm.StringMemory.revertLayout bs h.evm representable short
  exact ⟨_, revert_halts done, rfl⟩

end Solcore.SourceSemantics.Dynamic.StringPrim
