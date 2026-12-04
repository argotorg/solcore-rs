import Solcore.Prove.Tactic.ERC20.Scalar

/-! Two concrete mapping lookups and the uint256 storage write. -/
namespace Solcore.Prove.Tactic.ERC20

open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

variable (mem : MStoreLaw p) (hash : KeccakLaw p)
include mem hash

@[solcore_law] theorem lookupInner_law (m k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LookupInner.body p) LookupInner.evidence
      [.product (storedAt mappingTy(uintTy) m) (addressValue k)]) h
      (.ok (storedAt uintTy (mapSlot m k))) (hashMemory m k h.evm) := by
  solcore_run LookupInner

@[solcore_law] theorem indexInner_law (m k : Word) (h : Heap) :
    CallOutcome (applyFunction p IndexInner.instantiation IndexInner.evidence
      [storedAt mappingTy(uintTy) m, addressValue k]) h
      (.ok (storedAt uintTy (mapSlot m k))) (hashMemory m k h.evm) := by
  solcore_run IndexInner

@[solcore_law] theorem lookupOuter_law (m k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LookupOuter.body p) LookupOuter.evidence
      [.product (storedAt mappingTy(mappingTy(uintTy)) m) (addressValue k)]) h
      (.ok (storedAt mappingTy(uintTy) (mapSlot m k))) (hashMemory m k h.evm) := by
  solcore_run LookupOuter

@[solcore_law] theorem indexOuter_law (m k : Word) (h : Heap) :
    CallOutcome (applyFunction p IndexOuter.instantiation IndexOuter.evidence
      [storedAt mappingTy(mappingTy(uintTy)) m, addressValue k]) h
      (.ok (storedAt mappingTy(uintTy) (mapSlot m k))) (hashMemory m k h.evm) := by
  solcore_run IndexOuter

omit mem hash
variable (store : SStoreLaw p)
include store

@[solcore_law] theorem storeTypeWord_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreTypeWord.body p) [] [.word k, .word v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreTypeWord

@[solcore_law] theorem storeTypeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreTypeUint.body p) [] [.word k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreTypeUint

@[solcore_law] theorem storeUint_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (StoreUint.body p) [] [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run StoreUint

end Solcore.Prove.Tactic.ERC20
