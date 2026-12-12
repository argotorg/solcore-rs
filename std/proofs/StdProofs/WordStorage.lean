import StdProofs.Derive
import StdProofs.Frame

/-! A word in storage: `StorageType<word>`'s store and load, the slot of a `storage<word>` reference
(`Typedef.rep`), and the reference's write, store, assignment and load. A write is one
`solcore_derive` each; `CanStore.store` and `Assign.assign` call `CanWrite.write`, so they run with
the caller's evidence of `storage<word>: CanWrite<word>`. A read's result reads the slot, so its
law is written out. The tests (`StdProofsTest/TWordStorage.lean`) state the same runs as `Returns`
and `EntryReturns`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open StdTypes

open Sol.Std.std
set_option quotPrecheck false
local notation "canWrite" => (⟨.declaration CanWrite.id, storageTy(.word), [.word]⟩ : ProgramPredicate)
local notation "writeEvidence" => TraitEvidence.implementation canWrite
  (.declaration «impl#CanWrite<storage(word),word>».id) []

solcore_prepare Sol.Std.std.«impl#StorageType<word>».load.definition as TypeLoadWord
solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition as SlotWord at [.word]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem TypeLoadWord.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadWord.body p) [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadWord

/-- `Typedef.rep(storage(k))` at `storage<word>` is the slot `k`. -/
@[solcore_law] theorem SlotWord.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (SlotWord.body p) [] [storedAt wordTy k]) h (.ok (.word k)) h.evm := by
  solcore_run SlotWord [storageRef]
end

solcore_derive Sol.Std.std.«impl#StorageType<word>».store.definition as StoreTypeWord
  | (k v : Word) => [.word k, .word v] yields (.ok .unit) leaving (Evm.sstore k v)

-- `CanWrite<storage<word>, word>.write(storage(k), v)` writes `v` to slot `k`.
solcore_derive Sol.Std.std.«impl#CanWrite<storage(word),word>».write.definition as WriteWord
  | (k v : Word) => [storedAt wordTy k, .word v] yields (.ok .unit) leaving (Evm.sstore k v)

-- `CanStore<storage<word>, word>.store(storage(k), v)`, with the caller's evidence of
-- `storage<word>: CanWrite<word>`, writes `v` to slot `k`.
solcore_derive Sol.Std.std.«impl#CanStore<storage(word),word>».store.definition as StoreWord
  with [(canWrite, writeEvidence)]
  | (k v : Word) => [storedAt wordTy k, .word v] yields (.ok .unit) leaving (Evm.sstore k v)

-- `Assign.assign(storage(k), v)` at `storage<word>`, through `CanWrite`, writes `v` to slot `k`.
solcore_derive Sol.Std.std.«impl#Assign<$0,$1>».assign.definition as AssignWord
  at [storageTy(.word), .word] with [(canWrite, writeEvidence)]
  | (k v : Word) => [storedAt wordTy k, .word v] yields (.ok .unit) leaving (Evm.sstore k v)

solcore_prepare Sol.Std.std.«impl#CanStore<storage(word),word>».load.definition as LoadWord

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `CanStore<storage<word>, word>.load(storage(k))` returns slot `k`'s word. -/
@[solcore_law] theorem LoadWord.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadWord.body p) [] [storedAt wordTy k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_run LoadWord
end

/-! The names before plan V, kept until V10. -/

@[deprecated StoreTypeWord.law (since := "2026-12-12")]
theorem write_law : type_of% @StoreTypeWord.law := @StoreTypeWord.law
@[deprecated TypeLoadWord.law (since := "2026-12-12")]
theorem read_law : type_of% @TypeLoadWord.law := @TypeLoadWord.law
@[deprecated SlotWord.law (since := "2026-12-12")]
theorem slot_law : type_of% @SlotWord.law := @SlotWord.law
@[deprecated WriteWord.law (since := "2026-12-12")]
theorem writeWord_law : type_of% @WriteWord.law := @WriteWord.law
@[deprecated StoreWord.law (since := "2026-12-12")]
theorem storeWord_law : type_of% @StoreWord.law := @StoreWord.law
@[deprecated AssignWord.law (since := "2026-12-12")]
theorem assign_law : type_of% @AssignWord.law := @AssignWord.law
@[deprecated LoadWord.law (since := "2026-12-12")]
theorem loadWord_law : type_of% @LoadWord.law := @LoadWord.law
@[deprecated storage_same (since := "2026-12-12")]
theorem sstore_slot : type_of% @storage_same := @storage_same
@[deprecated storage_other (since := "2026-12-12")]
theorem sstore_other : type_of% @storage_other := @storage_other

end Solcore.Prove.StdLaws
