import Solcore.Prove.Determinism.Terminal.Runtime
import Solcore.Prove.Tactic.Every

/-! How every run of a contract's runtime entry ends, lifted from one run by determinism:
`Returns.atRuntime` (a return ends the frame with STOP), `Outputs.atRuntime`, `Stops.atRuntime`
and `Reverts.atRuntimeExact`. Each takes the library's fault catalog and the runtime body's frame
(`Frame`'s `solcore_function_frame`); the runtime entry takes no argument. -/
namespace Solcore.Prove

open SourceSemantics Dynamic Eval Determinism
local instance : FormAdmission := .withFaults

variable {p : Program} {runtime : BodyInstance}
    (catalog : FaultCatalog p) (frame : FrameAdmitted p runtime.context runtime.source)
include catalog frame

/-- A runtime entry that returns stops: every run returns to the same heap, the frame ends with
STOP there, and the returned value is dropped. -/
theorem Returns.atRuntime (spec : Returns p runtime [] [] initial v final) :
    RuntimeStops p runtime initial final := by
  obtain ⟨run, same, safe⟩ := returns_every_entry catalog frame rfl spec
  have ends : ∀ {r k}, RuntimeEnds p runtime initial r k →
      r = .halted .stop ∧ k = ⟨freshCells (invokeBody p runtime [] []) ⟨[], initial⟩, final⟩ := by
    intro r k ended
    cases ended with
    | faults bad => exact absurd bad (safe _ _)
    | returns other => exact ⟨rfl, (same _ _ other).2⟩
  refine ⟨⟨_, _, .returns run, rfl, rfl⟩, fun first second => ?_⟩
  obtain ⟨rfl, rfl⟩ := ends first
  obtain ⟨rfl, rfl⟩ := ends second
  exact ⟨rfl, rfl⟩

theorem Outputs.atRuntime (spec : Outputs p runtime [] [] initial bytes final) :
    RuntimeOutputs p runtime initial bytes final :=
  (Outputs.atEntry catalog frame rfl spec).runtime

theorem Stops.atRuntime (spec : Stops p runtime [] [] initial final) :
    RuntimeStops p runtime initial final :=
  (Stops.atEntry catalog frame rfl spec).runtime

theorem Reverts.atRuntimeExact (spec : Reverts p runtime [] [] initial bytes) :
    RuntimeRevertsExact p runtime initial bytes :=
  (Reverts.atEntryExact catalog frame rfl spec).runtime

end Solcore.Prove
