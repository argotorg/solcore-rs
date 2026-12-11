import DerivedTest.LightSwitch
import DerivedTest.Token

/-! Plan T, lane K: `storeGeneric` and `loadGeneric` at two data types of this project with derived
storage laws, `Switch` (two constructors, no fields) and `Ownable` (one address field), through
`StorageType` at their `Generic` representations. -/

namespace Solcore.Prove.DerivedTest.TStorageGeneric
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_storage_generic_fns Sol.Main.LightSwitch.Switch as SwitchGeneric
solcore_storage_generic_fns Sol.Main.ownable.Ownable as OwnableGeneric

-- `storeGeneric(k, On)` writes the tag 1 at `k`.
example {p : Program} (ext : Sol.Main.program.Extends p) (k : Word) (h : Heap) :
    CallOutcome (applyFunction p SwitchGeneric.StoreGeneric.instantiation SwitchGeneric.StoreGeneric.evidence
      [.word k, LightSwitch.Sw.On]) h (.ok .unit) (Evm.sstore k (Word.ofNatModulo 1) h.evm) :=
  SwitchGeneric.StoreGeneric.law_On ext k h

#print axioms SwitchGeneric.StoreGeneric.law_Off
#print axioms SwitchGeneric.LoadGeneric.law
#print axioms SwitchGeneric.Rep.TypeLoad.law
#print axioms OwnableGeneric.StoreGeneric.law
#print axioms OwnableGeneric.LoadGeneric.law
end Solcore.Prove.DerivedTest.TStorageGeneric
