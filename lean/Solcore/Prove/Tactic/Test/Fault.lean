import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Tactic

/-! The prelude method inherited by std applies a builtin supplied as an argument. -/
namespace Solcore.Prove.Tactic.Test.Fault

open Solcore Solcore.Prove Solcore.Prove.Eval Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic

solcore_prepare Sol.Prelude.invokable1.invoke.definition as Invoke in Sol.Std.program at [.word, .unit]

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem invoke_fault_law (code : Core.Word) (small : code.val < 256) (h : Heap) :
    (invokeBody p (Invoke.body p) [] [.builtin ⟨.panic⟩, .word code]).outcome h =
      some (.error (.fault (.panic (UInt8.ofNat code.val))), { h with cells := h.cells ++
        [⟨.function .word .unit, some (.builtin ⟨.panic⟩), none⟩,
         ⟨.word, some (.word code), none⟩] }) := by
  solcore_run Invoke [small]

theorem invoke_reverts (f : Value) (isPanic : f = .builtin ⟨.panic⟩)
    (code : Core.Word) (small : code.val < 256) (s : Evm.State) :
    Reverts p (Invoke.body p) [] [f, .word code] s
      (SourceCorePanics.revertData (UInt8.ofNat code.val)).data.toList := by
  subst f
  solcore_result Invoke

#print axioms invoke_fault_law
#print axioms invoke_reverts

end Solcore.Prove.Tactic.Test.Fault
