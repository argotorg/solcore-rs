import Solcore.Prove.Determinism.FaultAdmission
import Solcore.Prove.Load.Test.Main

/-! The two loaded fixtures satisfy the catalog premises shared by their every-run proofs. -/
namespace Solcore.Prove.Determinism.Test

theorem stdFaultCatalog : FaultCatalog Sol.Std.program := Sol.Std.faultCatalog
theorem mainFaultCatalog : FaultCatalog Sol.Main.program := Sol.Main.faultCatalog

end Solcore.Prove.Determinism.Test
