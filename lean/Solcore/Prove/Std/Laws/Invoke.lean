import Solcore.Prove.Std.Laws.Values

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Prelude.invokable1.invoke.definition as Invoke in Sol.Std.program at [.word, .unit]

variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem invoke_fault_law (code : Core.Word) (small : code.val < 256) (h : Heap) :
    CallOutcome (invokeBody p (Invoke.body p) [] [.builtin ⟨.panic⟩, .word code]) h
      (.error (.fault (.panic (UInt8.ofNat code.val)))) h.evm := by
  solcore_run Invoke [small]

theorem invoke_reverts (f : Value) (isPanic : f = .builtin ⟨.panic⟩)
    (code : Core.Word) (small : code.val < 256) (s : Evm.State) :
    Reverts p (Invoke.body p) [] [f, .word code] s
      (SourceCorePanics.revertData (UInt8.ofNat code.val)).data.toList := by
  subst f
  solcore_result Invoke

end Solcore.Prove.StdLaws
