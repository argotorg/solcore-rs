import Solcore.Prove.Determinism.FaultAdmission
import Solcore.Prove.Load.Test.Main

/-! The two loaded fixtures satisfy the catalog premises shared by their every-run proofs. -/
namespace Solcore.Prove.Determinism.Test

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem stdFaultCatalog : FaultCatalog Sol.Std.program := ⟨by rfl, by decide, by decide⟩
theorem mainFaultCatalog : FaultCatalog Sol.Main.program := ⟨by rfl, by decide, by decide⟩

end Solcore.Prove.Determinism.Test
