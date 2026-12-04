import Solcore.Prove.Tactic.ERC20.Path
import Solcore.Prove.Tactic.ERC20.Fields
import Solcore.Prove.Tactic.ERC20.Mapping
import Solcore.Prove.Tactic.ERC20.State
import Solcore.Prove.Tactic.Test.Storage

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem repStorageAddress_law (x : Word) (h : Heap) :
    CallOutcome (invokeBody p (RepStorageAddress.body p) [] [storedAt addressTy x]) h
      (.ok (.word x)) h.evm := by
  solcore_run RepStorageAddress [storageRef]

variable (read : Test.Storage.SLoadLaw p)
include read

@[solcore_law] theorem typeLoadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadAddress.body p) [] [.word k]) h
      (.ok (addressValue (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadAddress [wrapped]

@[solcore_law] theorem loadAddress_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadAddress.body p) [] [storedAt addressTy k]) h
      (.ok (addressValue (h.evm.storage k))) h.evm := by
  solcore_run LoadAddress

@[solcore_law] theorem typeLoadUint_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (TypeLoadUint.body p) [] [.word k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run TypeLoadUint [wrapped]

@[solcore_law] theorem loadUint_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (LoadUint.body p) [] [storedAt uintTy k]) h
      (.ok (uintValue (h.evm.storage k))) h.evm := by
  solcore_run LoadUint

omit read

@[solcore_law] theorem assignUint_law (write : SStoreLaw p) (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (AssignUint.body p) AssignUint.evidence [storedAt uintTy k, uintValue v]) h
      (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run AssignUint

variable (add : AddLaw p)
include add

@[solcore_law] theorem uintUnitSize_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (UintUnitSize.body p) UintUnitSize.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run UintUnitSize

@[solcore_law] theorem wordUnitSize_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (WordUnitSize.body p) WordUnitSize.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_run WordUnitSize

@[solcore_law] theorem sizeUintUint_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeUintUint.body p) SizeUintUint.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run SizeUintUint

@[solcore_law] theorem sizeAddressUint_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeAddressUint.body p) SizeAddressUint.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 2))) h.evm := by
  solcore_run SizeAddressUint

@[solcore_law] theorem sizeAddressUintUint_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SizeAddressUintUint.body p) SizeAddressUintUint.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run SizeAddressUintUint

@[solcore_law] theorem supplySize_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (SupplySize.body p) SupplySize.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 3))) h.evm := by
  solcore_run SupplySize

@[solcore_law] theorem balancesSize_law (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (BalancesSize.body p) BalancesSize.evidence [proxy]) h
      (.ok (.word (Word.ofNatModulo 4))) h.evm := by
  solcore_run BalancesSize

omit ext
variable (main : Sol.Main.program.Extends p)
include main

@[solcore_law] theorem owner_law (h : Heap) :
    CallOutcome (applyFunction p Owner.instantiation [] []) h
      (.ok (storedAt addressTy ownerSlot)) h.evm := by
  have std := Sol.Main.extends.trans main
  solcore_run Owner

@[solcore_law] theorem supply_law (h : Heap) :
    CallOutcome (applyFunction p Supply.instantiation [] []) h
      (.ok (storedAt uintTy supplySlot)) h.evm := by
  have std := Sol.Main.extends.trans main
  solcore_run Supply

@[solcore_law] theorem balances_law (h : Heap) :
    CallOutcome (applyFunction p Balances.instantiation [] []) h
      (.ok (storedAt mappingTy(uintTy) balancesSlot)) h.evm := by
  have std := Sol.Main.extends.trans main
  solcore_run Balances

end Solcore.Prove.Tactic.ERC20
