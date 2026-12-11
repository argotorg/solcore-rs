import StdProofs.Values

/-! The prelude's `invokable1.invoke` at the builtin `panic` (ported from solcore-lean's
`Std/Laws/Invoke.lean`; unchanged against the head std), and `invokable0.invoke` on a closure with
no parameter that returns unit or a `uint256`: the closure's own application, on the caller's cells
and the two that `invoke`'s parameters take. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Prelude.invokable1.invoke.definition as Invoke in Sol.Std.program at [.word, .unit]
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeClosureUnit in Sol.Std.program at [.unit]
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeClosureUint in Sol.Std.program at [uintTy]

/-- A cell that holds a value. -/
local macro "cell " t:term:max v:term:max : term => `(({ type := $t, value := some $v } : Cell))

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

@[solcore_law] theorem invokeUnit_closure (fn : Closure) (h : Heap) :
    (invokeBody p (InvokeClosureUnit.body p) [] [.closure fn, .unit]).outcome h =
      (closureStep evalFunctionStatements p fn []).outcome
        ⟨h.cells ++ [cell (.function .unit .unit) (.closure fn), cell .unit .unit], h.evm⟩ := by
  solcore_run InvokeClosureUnit
  generalize (closureStep evalFunctionStatements p fn []).outcome _ = o
  rcases o with _ | ⟨_ | _, _⟩ <;> rfl

@[solcore_law] theorem invokeUint_closure (fn : Closure) (h : Heap) :
    (invokeBody p (InvokeClosureUint.body p) [] [.closure fn, .unit]).outcome h =
      (closureStep evalFunctionStatements p fn []).outcome
        ⟨h.cells ++ [cell (.function .unit uintTy) (.closure fn), cell .unit .unit], h.evm⟩ := by
  solcore_run InvokeClosureUint
  generalize (closureStep evalFunctionStatements p fn []).outcome _ = o
  rcases o with _ | ⟨_ | _, _⟩ <;> rfl

end Solcore.Prove.StdLaws
