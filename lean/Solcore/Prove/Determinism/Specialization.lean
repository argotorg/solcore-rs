import Solcore.Prove.Determinism.Transport
import Solcore.SourceSemantics.Internal.Compiled.Origins

/-! Admission at the output of the frontend specializer. -/
namespace Solcore.Prove.Determinism

open Frontend SourceInference SourceSpecialization SourceSemantics

theorem specializeFunction_shape (h : specializeFunction sig f supplied = .ok result) :
    SameSourceShape f.typedBody result.function.typedBody := by
  rw [SourceCompiledLocalReadOrigins.specializeFunction_applied h]
  exact shape_specialize _ _

variable [policy : FormAdmission]

theorem specializeFunction_sourceOK (h : specializeFunction sig f supplied = .ok result)
    (src : sourceOK f.typedBody) : sourceOK result.function.typedBody := by
  rw [SourceCompiledLocalReadOrigins.specializeFunction_applied h]
  exact sourceOK_specialize _ src

end Solcore.Prove.Determinism
