import StdProofs.ABI.Output
import StdProofs.Base.Runs
import Solcore.Prove.Tactic.Callback

/-! Composition at the callback selected by runtime dispatch. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word wordModulus)

local notation "w32" => Word.ofNatModulo 32
local notation "memBytes" => storageRef Sol.Std.std.memory.id (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

/-- The post-callback buffer starts beyond the free-pointer word, with room for all encoder writes. -/
def OutputSpace (size : Nat) (s : Evm.State) : Prop :=
  96 ≤ (freePtr s).val ∧ (freePtr s).val + size ≤ wordModulus

theorem OutputSpace.of_guard {s : Evm.State} (guard : freePtr s = Word.ofNatModulo 128)
    {size : Nat} (width : size = 32 ∨ size = 64) : OutputSpace size s := by
  rcases width with rfl | rfl <;> unfold OutputSpace <;> rw [guard] <;> decide

/-- The encoder produces a bytes buffer. Reading its length and executing RETURN yields these bytes and state. -/
def BufferOutput (encode : Value → EvalM Value) (v : Value) (s : Evm.State) (bytes : Evm.Bytes)
    (final : Evm.State) : Prop :=
  ∃ ptr : Word, (∀ cells, CallOutcome (encode v) ⟨cells,s⟩ (.ok (memBytes ptr)) final) ∧
    ptr.val + 32 ≤ wordModulus ∧
    frameOutput (ptr.add w32) (Evm.readWord final.memory ptr.val) (grow final (ptr.val + 32)) = (.output bytes, final)

solcore_data unitEncoder : Program → Value → EvalM Value := fun p v => applyFunction p EncodeUnit.instantiation EncodeUnit.evidence [v]
solcore_data boolEncoder : Program → Value → EvalM Value := fun p v => applyFunction p EncodeBool.instantiation EncodeBool.evidence [v]
solcore_data uintEncoder : Program → Value → EvalM Value := fun p v => applyFunction p EncodeUint.instantiation EncodeUint.evidence [v]
solcore_data addressEncoder : Program → Value → EvalM Value := fun p v => applyFunction p EncodeAddress.instantiation EncodeAddress.evidence [v]

theorem unitBuffer {p} (ext : Sol.Std.program.Extends p) {s : Evm.State} (space : OutputSpace 32 s) :
    BufferOutput (unitEncoder p) .unit s [] (unitEncoded s) := by
  refine ⟨freePtr s, fun cells => abiEncodeUnit_law ext ⟨cells,s⟩ space.2, space.2, ?_⟩
  simpa only [unitDispatchEnd, if_pos space.2] using unitDispatchEnd_output s space.1 space.2

private theorem wordFinish (s : Evm.State) (word : Word) (space : OutputSpace 64 s) :
    let t := wordEncoded s word
    let ptr := freePtr s
    frameOutput (ptr.add w32) (Evm.readWord t.memory ptr.val) (grow t (ptr.val + 32)) = (.output (Evm.wordBytes word), t) := by
  have h := wordDispatchEnd_output s word space.1 space.2
  rw [wordDispatchEnd, wordAllocation_fits s word space.2] at h
  exact h

theorem boolBuffer {p} (ext : Sol.Std.program.Extends p) (b : Bool) {s : Evm.State} (space : OutputSpace 64 s) :
    BufferOutput (boolEncoder p) (.bool b) s (Evm.wordBytes (flagWord b)) (wordEncoded s (flagWord b)) := by
  have fits := space.2
  exact ⟨freePtr s, fun cells => abiEncodeBool_law ext b ⟨cells,s⟩ fits, by omega, wordFinish s _ space⟩

theorem uintBuffer {p} (ext : Sol.Std.program.Extends p) (w : Word) {s : Evm.State} (space : OutputSpace 64 s) :
    BufferOutput (uintEncoder p) (uintValue w) s (Evm.wordBytes w) (wordEncoded s w) := by
  have fits := space.2
  exact ⟨freePtr s, fun cells => abiEncodeUint_law ext w ⟨cells,s⟩ fits, by omega, wordFinish s _ space⟩

theorem addressBuffer {p} (ext : Sol.Std.program.Extends p) (w : Word) {s : Evm.State} (space : OutputSpace 64 s) :
    BufferOutput (addressEncoder p) (addressValue w) s (Evm.wordBytes w) (wordEncoded s w) := by
  have fits := space.2
  exact ⟨freePtr s, fun cells => abiEncodeAddress_law ext w ⟨cells,s⟩ fits, by omega, wordFinish s _ space⟩

/-- On a fault, dispatch propagates the stop. On a return, the continuation encodes in the actual post-state. -/
inductive AfterCallback (encode : Value → EvalM Value) (post : Except Stop Value → Heap → Prop) :
    Except Stop Value → Heap → Prop where
  | stopped (stop k) (done : post (.error stop) k) : AfterCallback encode post (.error stop) k
  | returned (v k bytes final) (buffer : BufferOutput encode v k.evm bytes final)
      (done : ∀ suffix, post (.error (.fault (.halted (.output bytes)))) ⟨k.cells ++ suffix,final⟩) : AfterCallback encode post (.ok v) k

/-- The selected specialization of do_exec, from the flat global call to the terminal observation. -/
def Composes (p : Program) (dispatch : BodyInstance) (dict : EvidenceEnvironment) (proxies : List Value)
    (fn : GlobalFunction) (flat : List Value) (s : Evm.State) (encode : Value → EvalM Value) : Prop :=
  ∀ (saved : List Cell) (post : Except Stop Value → Heap → Prop),
    CallFrom saved (applyFunction p fn.instantiation fn.evidence flat) s (AfterCallback encode post) →
    CallFrom saved (invokeBody p dispatch dict (proxies ++ [.global fn])) s post

theorem Composes.outputs {p d dict proxies fn flat s encode body v t bytes final}
    (route : Composes p d dict proxies fn flat s encode) (resolve : functionInstance? p fn.instantiation = some body)
    (method : Returns p body fn.evidence flat s v t) (buffer : BufferOutput encode v t bytes final) :
    OutputsBytes (invokeBody p d dict (proxies ++ [.global fn])) s bytes final := by
  apply CallWitness.outputs
  apply CallFrom.all
  apply route [] (fun r k => r = .error (.fault (.halted (.output bytes))) ∧ k.evm = final)
  apply CallWitness.fromPrefix
  apply (method.callback resolve).map
  rintro _ k ⟨rfl, state⟩
  exact .returned v k bytes final (state.symm ▸ buffer) (fun _ => ⟨rfl,rfl⟩)

theorem Composes.reverts {p d dict proxies fn flat s encode body bytes}
    (route : Composes p d dict proxies fn flat s encode) (resolve : functionInstance? p fn.instantiation = some body)
    (method : Reverts p body fn.evidence flat s bytes) :
    Reverts p d dict (proxies ++ [.global fn]) s bytes := by
  apply CallWitness.reverts
  apply CallFrom.all
  apply route [] (fun r _ => ∃ why, r = .error (.fault why) ∧ revertData? why = some bytes)
  apply CallWitness.fromPrefix
  apply (method.callback resolve).map
  rintro _ k ⟨why,rfl,data⟩
  exact .stopped (.fault why) k ⟨why,rfl,data⟩

/-- E4's terminal continuation fixes the reason and state and preserves the incoming cell prefix. -/
abbrev Framed (a : EvalM Value) (s : Evm.State) (r : Except Stop Value) (t : Evm.State) :=
  ∀ cells : List Cell, CallOutcome a ⟨cells,s⟩ r t

/-- Project the selected or enclosing frame's cell-prefix law to its terminal observation. -/
theorem Framed.outputs {action s bytes t}
    (law : Framed action s (.error (.fault (.halted (.output bytes)))) t) : OutputsBytes action s bytes t := by
  rintro ⟨cells,_⟩ rfl
  exact ⟨_, EvalM.faults_iff_outcome.mpr (law cells), rfl⟩

theorem Framed.reverts {p d dict args s why t bytes}
    (law : Framed (invokeBody p d dict args) s (.error (.fault why)) t) (data : revertData? why = some bytes) :
    Reverts p d dict args s bytes := by
  apply reverts_of_outcome data
  rintro ⟨cells,_⟩ rfl
  exact ⟨_, law cells⟩

private theorem framedEnd {a s r t} (run : ∀ saved, CallFrom saved a s
    (fun out k => out = r ∧ k.evm = t ∧ saved <+: k.cells)) : Framed a s r t := by
  intro cells
  apply callOutcome_of_append
  obtain ⟨_,⟨ks,st⟩,eq,rfl,rfl,more,kept⟩ := run cells cells (List.prefix_refl _)
  change cells ++ more = ks at kept
  exact ⟨more, kept.symm ▸ eq⟩

theorem Composes.framedOutput {p d dict proxies fn flat s encode v t bytes final}
    (route : Composes p d dict proxies fn flat s encode)
    (method : Framed (applyFunction p fn.instantiation fn.evidence flat) s (.ok v) t)
    (buffer : BufferOutput encode v t bytes final) :
    Framed (invokeBody p d dict (proxies ++ [.global fn])) s (.error (.fault (.halted (.output bytes)))) final := by
  apply framedEnd
  intro saved
  apply route
  intro cs prior
  refine ⟨_,_,method cs, .returned v _ bytes final buffer ?_⟩
  intro more
  exact ⟨rfl,rfl,List.prefix_append_of_prefix (List.prefix_append_of_prefix prior)⟩

theorem Composes.framedFault {p d dict proxies fn flat s encode why t}
    (route : Composes p d dict proxies fn flat s encode)
    (method : Framed (applyFunction p fn.instantiation fn.evidence flat) s (.error (.fault why)) t) :
    Framed (invokeBody p d dict (proxies ++ [.global fn])) s (.error (.fault why)) t := by
  apply framedEnd
  intro saved
  apply route
  intro cs prior
  exact ⟨_,_,method cs,.stopped _ _ ⟨rfl,rfl,List.prefix_append_of_prefix prior⟩⟩

/-- The witnessed observation and the cell-prefix equation consumed by the selector spine. -/
structure SelectedOutput (a : EvalM Value) (s : Evm.State) (bytes : Evm.Bytes) (final : Evm.State) : Prop where
  outputs : OutputsBytes a s bytes final
  framed : Framed a s (.error (.fault (.halted (.output bytes)))) final

structure SelectedRevert (p : Program) (d : BodyInstance) (dict : EvidenceEnvironment) (args : List Value)
    (s : Evm.State) (bytes : Evm.Bytes) (final : Evm.State) : Prop where
  reverts : Reverts p d dict args s bytes
  framed : Framed (invokeBody p d dict args) s (.error (.fault (.halted (.revert bytes)))) final

theorem Composes.selectedOutput {p d dict proxies fn flat s encode body v t bs final}
    (route : Composes p d dict proxies fn flat s encode) (resolve : functionInstance? p fn.instantiation = some body)
    (method : Returns p body fn.evidence flat s v t)
    (frame : Framed (applyFunction p fn.instantiation fn.evidence flat) s (.ok v) t)
    (buffer : BufferOutput encode v t bs final) :
    SelectedOutput (invokeBody p d dict (proxies ++ [.global fn])) s bs final :=
  ⟨route.outputs resolve method buffer, route.framedOutput frame buffer⟩

theorem Composes.selectedRevert {p d dict proxies fn flat s encode body bs t}
    (route : Composes p d dict proxies fn flat s encode) (resolve : functionInstance? p fn.instantiation = some body)
    (method : Reverts p body fn.evidence flat s bs)
    (frame : Framed (applyFunction p fn.instantiation fn.evidence flat) s (.error (.fault (.halted (.revert bs)))) t) :
    SelectedRevert p d dict (proxies ++ [.global fn]) s bs t :=
  ⟨route.reverts resolve method, route.framedFault frame⟩

end Solcore.Prove.StdLaws

