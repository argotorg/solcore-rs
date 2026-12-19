import Solcore.Prove.Determinism.FaultAdmission
import Solcore.Prove.Load.Test.Main

/-! The two loaded fixtures satisfy the catalog premises shared by their every-run proofs. -/
namespace Solcore.Prove.Determinism.Test

theorem stdFaultCatalog : FaultCatalog Sol.Std.program := Sol.Std.faultCatalog
theorem mainFaultCatalog : FaultCatalog Sol.Main.program := Sol.Main.faultCatalog

example : @programOK .withFaults Sol.Std.program := stdFaultCatalog.programOK
example : @programOK .withFaults Sol.Main.program := mainFaultCatalog.programOK
example : @programOK .successOnly Sol.Std.program := programOK_success stdFaultCatalog.programOK
example : @programOK .successOnly Sol.Main.program := programOK_success mainFaultCatalog.programOK

end Solcore.Prove.Determinism.Test
