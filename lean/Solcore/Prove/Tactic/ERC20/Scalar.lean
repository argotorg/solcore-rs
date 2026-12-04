import Solcore.Prove.Tactic.ERC20.Model

/-! Scalar representations and the size, addition and hashing laws used by the allowance path. -/
namespace Solcore.Prove.Tactic.ERC20

open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem sizeWord_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeWord.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeWord

@[solcore_law] theorem sizeAddress_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeAddress.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeAddress

@[solcore_law] theorem sizeUint_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeUint.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeUint

@[solcore_law] theorem sizeMap_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeMap.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run SizeMap

@[solcore_law] theorem sizeUnit_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeUnit.body p) [] [proxy]) h
      (.ok (.word (Word.ofNatModulo 0))) h.evm := by
  solcore_run SizeUnit

@[solcore_law] theorem repAddress_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepAddress.body p) [] [addressValue w]) h
      (.ok (.word w)) h.evm := by
  solcore_run RepAddress [wrapped]

@[solcore_law] theorem repUint_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepUint.body p) [] [uintValue w]) h
      (.ok (.word w)) h.evm := by
  solcore_run RepUint [wrapped]

@[solcore_law] theorem repStoredUint_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepStoredUint.body p) [] [storedAt uintTy w]) h
      (.ok (.word w)) h.evm := by
  solcore_run RepStoredUint [storageRef]

@[solcore_law] theorem repInnerMap_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepInnerMap.body p) [] [storedAt mappingTy(uintTy) w]) h
      (.ok (.word w)) h.evm := by
  solcore_run RepInnerMap [storageRef]

@[solcore_law] theorem repOuterMap_law (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepOuterMap.body p) [] [storedAt mappingTy(mappingTy(uintTy)) w]) h
      (.ok (.word w)) h.evm := by
  solcore_run RepOuterMap [storageRef]

variable (add : AddLaw p)
include add

@[solcore_law] theorem addWord_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p AddWord.instantiation [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_run AddWord

@[solcore_law] theorem plusWord_law (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (PlusWord.body p) [] [.word x, .word y]) h
      (.ok (.word (x.add y))) h.evm := by
  solcore_run PlusWord

omit add

@[solcore_law] theorem hash2_law (store : MStoreLaw p) (hash : KeccakLaw p) (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p Hash2.instantiation [] [.word x, .word y]) h
      (.ok (.word (mapSlot x y))) (hashMemory x y h.evm) := by
  solcore_run Hash2 [hash_input, mapSlot, hashMemory, Nat.max_assoc]

end Solcore.Prove.Tactic.ERC20
