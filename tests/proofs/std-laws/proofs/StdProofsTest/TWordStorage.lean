import StdProofs.WordStorage
import StdProofs.Base.AtEntry

/-! std's `storage<word>` laws (`WordStorage.lean`) as `Returns`, by `solcore_project`, and two of
them lifted to every run from std's entry (`EntryReturns`, by `Returns.atEntry`); then a load after
a store, which reads the stored word. `assignRef` at `storage<word>` has no law of its own, so
`solcore_project` has nothing to project: its `Returns` runs the body (`solcore_run`) through
`Assign.assign`'s law. -/

namespace Solcore.Prove.StdProofsTest.TWordStorage
open StdLaws Tactic Frontend SourceInference SourceSemantics Dynamic Eval StdTypes
open Core (Word)
open Sol.Std.std

set_option quotPrecheck false
local notation "canWrite" => (⟨.declaration CanWrite.id, storageTy(.word), [.word]⟩ : ProgramPredicate)
local notation "canAssign" => (⟨.declaration Assign.id, storageTy(.word), [.word]⟩ : ProgramPredicate)
local notation "writeEvidence" => TraitEvidence.implementation canWrite
  (.declaration «impl#CanWrite<storage(word),word>».id) []
local notation "assignEvidence" => TraitEvidence.implementation canAssign
  (.declaration «impl#Assign<$0,$1>».id) [writeEvidence]

solcore_prepare Sol.Std.std.assignRef.definition as AssignRefWord
  at [storageTy(.word), .word] with [(canAssign, assignEvidence)]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

theorem typeLoad_returns (k : Word) (s : Evm.State) :
    Returns p (TypeLoadWord.body p) [] [.word k] s (.word (s.storage k)) s := by
  solcore_project TypeLoadWord

theorem storeType_returns (k v : Word) (s : Evm.State) :
    Returns p (StoreTypeWord.body p) StoreTypeWord.evidence [.word k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_project StoreTypeWord

theorem slot_returns (k : Word) (s : Evm.State) :
    Returns p (SlotWord.body p) [] [storedAt wordTy k] s (.word k) s := by
  solcore_project SlotWord

theorem write_returns (k v : Word) (s : Evm.State) :
    Returns p (WriteWord.body p) WriteWord.evidence [storedAt wordTy k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_project WriteWord

theorem store_returns (k v : Word) (s : Evm.State) :
    Returns p (StoreWord.body p) StoreWord.evidence [storedAt wordTy k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_project StoreWord

theorem load_returns (k : Word) (s : Evm.State) :
    Returns p (LoadWord.body p) [] [storedAt wordTy k] s (.word (s.storage k)) s := by
  solcore_project LoadWord

theorem assign_returns (k v : Word) (s : Evm.State) :
    Returns p (AssignWord.body p) AssignWord.evidence [storedAt wordTy k, .word v] s .unit (Evm.sstore k v s) := by
  solcore_project AssignWord

theorem assignRef_returns (k v : Word) (s : Evm.State) :
    Returns p (AssignRefWord.body p) AssignRefWord.evidence [storedAt wordTy k, .word v] s
      .unit (Evm.sstore k v s) := by
  solcore_run AssignRefWord
end

section
open Determinism AtEntry

private theorem storeFrame : FrameAdmitted std (StoreWord.body std).context (StoreWord.body std).source :=
  std_method_frame Sol.Std.std.«impl#CanStore<storage(word),word>».signature
    Sol.Std.std.«impl#CanStore<storage(word),word>».store.signature Sol.Std.std.CanStore.signature
    Sol.Std.std.«impl#CanStore<storage(word),word>».store.definition 0

private theorem loadFrame : FrameAdmitted std (LoadWord.body std).context (LoadWord.body std).source :=
  std_method_frame Sol.Std.std.«impl#CanStore<storage(word),word>».signature
    Sol.Std.std.«impl#CanStore<storage(word),word>».load.signature Sol.Std.std.CanStore.signature
    Sol.Std.std.«impl#CanStore<storage(word),word>».load.definition 1

/-- Every run of `CanStore.store(storage(k), v)` at `storage<word>`, with its caller's evidence of
`storage<word>: CanWrite<word>`, returns and leaves slot `k` set to `v`. -/
theorem store_every (k v : Word) (s : Evm.State) :
    EntryReturns std (StoreWord.body std) StoreWord.evidence [storedAt wordTy k, .word v] s .unit (Evm.sstore k v s) :=
  Returns.atEntry catalog storeFrame rfl (store_returns (.refl _) k v s)

/-- Every run of `CanStore.load(storage(k))` at `storage<word>` returns slot `k` and leaves the
state as it was. -/
theorem load_every (k : Word) (s : Evm.State) :
    EntryReturns std (LoadWord.body std) [] [storedAt wordTy k] s (.word (s.storage k)) s :=
  Returns.atEntry catalog loadFrame rfl (load_returns (.refl _) k s)

/-- After a store of `v` at slot `k`, every run of `load` at slot `k` returns `v`. -/
theorem load_after_store_every (k v : Word) (s : Evm.State) :
    EntryReturns std (LoadWord.body std) [] [storedAt wordTy k] (Evm.sstore k v s) (.word v) (Evm.sstore k v s) := by
  have run := load_every k (Evm.sstore k v s)
  rwa [storage_same] at run
end

end Solcore.Prove.StdProofsTest.TWordStorage
