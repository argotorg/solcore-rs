import StdProofs
import Sol.Main

/-! trait/LightSwitch, the module `LightSwitch` of `Sol.Main`, proved with std's laws and the laws
`solcore_storage_derived` gives for `Switch`'s derived storage impls: the `state` field holds
`Switch`'s tag, `Off` as 0 and `On` as 1. `flip` loads the field by its derived `CanStore.load`,
calls `Toggle.toggle` and assigns the result by std's `Assign` at `storage<Switch>`; `isOn` matches
on the loaded value. Each method theorem is one `solcore_run` with the stored tag as its fact. -/

namespace Solcore.Prove.DerivedTest.LightSwitch
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_storage_derived Sol.Main.LightSwitch.Switch as Sw

solcore_field Sol.Main.LightSwitch.LightSwitch.contract["state"] as State, stateSlot
solcore_prepare Sol.Main.LightSwitch.«impl#Toggle<Switch>».toggle.definition as Toggle
solcore_prepare Sol.Main.LightSwitch.LightSwitch.contract["isOn"] as IsOn
solcore_prepare Sol.Main.LightSwitch.LightSwitch.contract["flip"] as Flip

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `toggle` swaps the two switch values. -/
@[solcore_law] theorem toggle_off (h : Heap) :
    CallOutcome (invokeBody p (Toggle.body p) [] [Sw.Off]) h (.ok Sw.On) h.evm := by
  solcore_run Toggle

@[solcore_law] theorem toggle_on (h : Heap) :
    CallOutcome (invokeBody p (Toggle.body p) [] [Sw.On]) h (.ok Sw.Off) h.evm := by
  solcore_run Toggle

/-- `isOn()` is `true` when the stored tag is 1. -/
theorem isOn_on (s : Evm.State) (tag : s.storage stateSlot = Word.ofNatModulo 1) :
    Returns p (IsOn.body p) [] [] s (.bool true) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
  solcore_run IsOn [tag, one]

/-- `isOn()` is `false` when the stored tag is 0. -/
theorem isOn_off (s : Evm.State) (tag : s.storage stateSlot = Word.zero) :
    Returns p (IsOn.body p) [] [] s (.bool false) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run IsOn [tag]

/-- `flip()` from off writes tag 1. -/
theorem flip_off (s : Evm.State) (tag : s.storage stateSlot = Word.zero) :
    Returns p (Flip.body p) [] [] s .unit (Evm.sstore stateSlot (Word.ofNatModulo 1) s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Flip [tag]

/-- `flip()` from on writes tag 0. -/
theorem flip_on (s : Evm.State) (tag : s.storage stateSlot = Word.ofNatModulo 1) :
    Returns p (Flip.body p) [] [] s .unit (Evm.sstore stateSlot Word.zero s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
  solcore_run Flip [tag, one]

end

#print axioms Sw.Load.law
#print axioms Sw.Write.law_Off
#print axioms Sw.Write.law_On
#print axioms Sw.Store.law_Off
#print axioms Sw.Store.law_On
#print axioms Sw.Assign.law_Off
#print axioms Sw.Assign.law_On
#print axioms Sw.To.law_Off
#print axioms Sw.To.law_On
#print axioms Sw.From.law_Off
#print axioms Sw.From.law_On
#print axioms Sw.Size.law
#print axioms toggle_off
#print axioms toggle_on
#print axioms isOn_on
#print axioms isOn_off
#print axioms flip_off
#print axioms flip_on

end Solcore.Prove.DerivedTest.LightSwitch
