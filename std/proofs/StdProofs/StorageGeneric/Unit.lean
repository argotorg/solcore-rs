import StdProofs.Storage

/-! The values `StorageGeneric`'s generator states its laws in, and the laws at `()`.

- `sumType f g` is `sum<f, g>` as a source type; `inlValue f g v` and `inrValue f g v` are `inl(v)`
  and `inr(v)` at it.
- `storage_constructed` folds `storage<t>` built from a word into `storedAt t w`; the generated
  proofs pass it to `solcore_run`.
- `()` is the one leaf whose `CanStore`, `CanWrite` and `StorageType` impls are in
  `std/StorageGeneric.sol` rather than `std.sol`: its load returns `()` and reads nothing, its write
  and store leave the state (`unitLoad_law`, `unitWrite_law`, `unitStore_law`,
  `UnitType.Load.law`, `UnitType.Store.law`). -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

-- `sum<f, g>` as a source type.
solcore_data sumType : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty := fun f g =>
  TypeSystem.Ty.application (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Prelude.sum.id)) f) g

-- `inl(v)` and `inr(v)` at `sum<f, g>`.
solcore_data inlValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value := fun f g v =>
  .constructed ⟨⟨Sol.Prelude.sum.id, 0⟩, [(⟨Sol.Prelude.sum.id, 0⟩, f), (⟨Sol.Prelude.sum.id, 1⟩, g)],
    [f], .application (.application (.constructor (.declaration Sol.Prelude.sum.id)) f) g⟩ [v]
solcore_data inrValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value := fun f g v =>
  .constructed ⟨⟨Sol.Prelude.sum.id, 1⟩, [(⟨Sol.Prelude.sum.id, 0⟩, f), (⟨Sol.Prelude.sum.id, 1⟩, g)],
    [g], .application (.application (.constructor (.declaration Sol.Prelude.sum.id)) f) g⟩ [v]

/-- A parent impl builds `storage(base)` in constructor form. In the `solcore_constructed` set but
not a simp lemma, since other proofs unfold `storageRef`: the generated proofs pass it. -/
@[solcore_constructed] theorem storage_constructed (t : TypeSystem.Ty) (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.storage.id, 0⟩, [(⟨Sol.Std.std.storage.id, 0⟩, t)],
      [.constructor (.builtin .word)], .application (.constructor (.declaration Sol.Std.std.storage.id)) t⟩
      [.word w] = storedAt t w := rfl

solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(()),()>».load.definition as UnitLoad
solcore_prepare Sol.Std.StorageGeneric.«impl#CanWrite<storage(()),()>».write.definition as UnitWrite
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(()),()>».store.definition as UnitStore
  with evidenceDictionary [implEvidence Sol.Std.StorageGeneric.«impl#CanWrite<storage(()),()>».signature [] []]
solcore_prepare Sol.Std.StorageGeneric.«impl#StorageType<()>».load.definition as UnitType.Load
solcore_prepare Sol.Std.StorageGeneric.«impl#StorageType<()>».store.definition as UnitType.Store

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `CanStore<storage<()>, ()>.load` returns `()` and reads nothing. -/
@[solcore_law] theorem unitLoad_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitLoad.body p) [] [storedAt (.constructor (.builtin .unit)) k]) h
      (.ok .unit) h.evm := by
  solcore_run UnitLoad

/-- `CanWrite<storage<()>, ()>.write` and `CanStore<storage<()>, ()>.store` leave the state. -/
@[solcore_law] theorem unitWrite_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitWrite.body p) [] [storedAt (.constructor (.builtin .unit)) k, .unit]) h
      (.ok .unit) h.evm := by
  solcore_run UnitWrite

@[solcore_law] theorem unitStore_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitStore.body p) UnitStore.evidence
      [storedAt (.constructor (.builtin .unit)) k, .unit]) h (.ok .unit) h.evm := by
  solcore_run UnitStore

/-- `StorageType<()>.load` returns `()` and reads nothing. -/
@[solcore_law] theorem UnitType.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitType.Load.body p) [] [.word k]) h (.ok .unit) h.evm := by
  solcore_run UnitType.Load

/-- `StorageType<()>.store` leaves the state. -/
@[solcore_law] theorem UnitType.Store.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitType.Store.body p) [] [.word k, .unit]) h (.ok .unit) h.evm := by
  solcore_run UnitType.Store

end

end Solcore.Prove.StdLaws
