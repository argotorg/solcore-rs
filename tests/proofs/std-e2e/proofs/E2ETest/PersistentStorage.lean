import StdProofs
import Sol.Main

/-! `tests/e2e/persistent-storage`, the module `persistent_storage` of `Sol.Main`, proved with
std's laws: the stored `uint256` read back, and its write. -/

namespace Solcore.Prove.E2ETest.PersistentStorage
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_field Sol.Main.persistent_storage.PersistentStorage.contract["stored"] as Stored, storedSlot
solcore_prepare Sol.Main.persistent_storage.PersistentStorage.contract["initialValue"] as InitialValue
solcore_prepare Sol.Main.persistent_storage.PersistentStorage.contract["setStored"] as SetStored
solcore_prepare Sol.Main.persistent_storage.PersistentStorage.contract["valueAfterSend"] as ValueAfterSend

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem initialValue_returns (s : Evm.State) :
    Returns p (InitialValue.body p) [] [] s (uintValue (s.storage storedSlot)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run InitialValue

theorem setStored_returns (v : Word) (s : Evm.State) :
    Returns p (SetStored.body p) [] [uintValue v] s .unit (Evm.sstore storedSlot v s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SetStored

theorem valueAfterSend_returns (s : Evm.State) :
    Returns p (ValueAfterSend.body p) [] [] s (uintValue (s.storage storedSlot)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run ValueAfterSend
end
end Solcore.Prove.E2ETest.PersistentStorage
