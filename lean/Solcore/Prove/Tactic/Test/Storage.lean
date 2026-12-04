import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Tactic
import Solcore.Evm.Operations

open Solcore Solcore.Prove Solcore.Prove.Eval Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic

/-! The storage method chain, conditional on the two assembly opcode outcomes. -/
namespace Solcore.Prove.Tactic.Test.Storage

open Sol.Std.std
set_option quotPrecheck false
local notation "SWord" => TypeSystem.Ty.nominal storage.id [.word]
local notation "canStore" => (⟨.declaration CanStore.id, SWord, [.word]⟩ : ProgramPredicate)
local notation "canAssign" => (⟨.declaration Assign.id, SWord, [.word]⟩ : ProgramPredicate)
local notation "storeEv" => TraitEvidence.implementation canStore
  (.declaration «impl#CanStore<storage(word),word>».id) []
local notation "assignEv" => TraitEvidence.implementation canAssign
  (.declaration «impl#Assign<$0,$1>».id) [storeEv]

solcore_prepare Sol.Std.opcodes.sload.signature as SLoad
solcore_prepare Sol.Std.opcodes.sstore.signature as SStore
solcore_prepare Sol.Std.std.«impl#StorageType<word>».load.definition as Read
solcore_prepare Sol.Std.std.«impl#StorageType<word>».store.definition as Write
solcore_prepare Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignWord
  at [SWord, .word] with [(canStore, storeEv)]
solcore_prepare Sol.Std.std.assignRef.definition as AssignRef
  at [SWord, .word] with [(canAssign, assignEv)]
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as Slot at [.word]
solcore_prepare Sol.Std.std.«impl#CanStore<storage(word),word>».store.definition as StoreWord

def storageValue (id : Resolved.DeclarationId) (k : Core.Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, .word)], [.word], TypeSystem.Ty.nominal id [.word]⟩ [.word k]
local notation "stored" => storageValue Sol.Std.std.storage.id

/-- Storage reads keep the entering state and caller's cells. -/
abbrev SLoadLaw (p : SourceSemantics.Program) := ∀ (k : Core.Word) (h : Heap),
  CallOutcome (applyFunction p SLoad.instantiation [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm

/-- Storage writes keep the caller's cells and update the entering state. -/
abbrev SStoreLaw (p : SourceSemantics.Program) := ∀ (k v : Core.Word) (h : Heap),
  CallOutcome (applyFunction p SStore.instantiation [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm)

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem read_law (opcode : SLoadLaw p) (k : Core.Word) (h : Heap) :
    CallOutcome (invokeBody p (Read.body p) [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_run Read

@[solcore_law] theorem write_law (opcode : SStoreLaw p) (k v : Core.Word) (h : Heap) :
    CallOutcome (invokeBody p (Write.body p) [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run Write

theorem read_returns (opcode : SLoadLaw p) (k : Core.Word) (s : Evm.State) :
    Returns p (Read.body p) [] [.word k] s (.word (s.storage k)) s := by
  solcore_result Read

theorem write_returns (opcode : SStoreLaw p) (k v : Core.Word) (s : Evm.State) :
    Returns p (Write.body p) [] [.word k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_result Write

@[solcore_law] theorem slot_law (k : Core.Word) (h : Heap) :
    CallOutcome (invokeBody p (Slot.body p) [] [stored k]) h (.ok (.word k)) h.evm := by
  solcore_run Slot [storageValue]

theorem slot_returns (k : Core.Word) (s : Evm.State) :
    Returns p (Slot.body p) [] [stored k] s (.word k) s := by
  solcore_result Slot

@[solcore_law] theorem storeWord_law (opcode : SStoreLaw p) (k v : Core.Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreWord.body p) [] [stored k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreWord

theorem storeWord_returns (opcode : SStoreLaw p) (k v : Core.Word) (s : Evm.State) :
    Returns p (StoreWord.body p) [] [stored k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_result StoreWord

@[solcore_law] theorem assign_law (opcode : SStoreLaw p) (k v : Core.Word) (h : Heap) :
    CallOutcome (invokeBody p (AssignWord.body p) AssignWord.evidence [stored k, .word v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run AssignWord

theorem assign_returns (opcode : SStoreLaw p) (k v : Core.Word) (s : Evm.State) :
    Returns p (AssignWord.body p) AssignWord.evidence [stored k, .word v] s
      .unit (Evm.sstore k v s) := by
  solcore_result AssignWord

theorem assignRef_returns (opcode : SStoreLaw p) (k v : Core.Word) (s : Evm.State) :
    Returns p (AssignRef.body p) AssignRef.evidence [stored k, .word v] s
      .unit (Evm.sstore k v s) := by
  solcore_run AssignRef

#print axioms read_law
#print axioms write_law
#print axioms slot_law
#print axioms storeWord_law
#print axioms assign_law
#print axioms read_returns
#print axioms write_returns
#print axioms slot_returns
#print axioms storeWord_returns
#print axioms assign_returns
#print axioms assignRef_returns

end Solcore.Prove.Tactic.Test.Storage
