import Solcore.Prove.Determinism.Evaluator
import Solcore.Prove.Determinism.Test.LoadedCatalog
import Solcore.Prove.Tactic.ERC20.Approve

namespace Solcore.Prove.Determinism.Test

open SourceSemantics SourceSemantics.Dynamic Eval Tactic.ERC20
open Core (Word)
local instance : FormAdmission := .withFaults

local notation "approveBody" => Approve.body Sol.Main.program

private theorem approveFrame : FrameAdmitted Sol.Main.program (approveBody).context (approveBody).source :=
  function_frame mainFaultCatalog.bodies (functionInstance?_sound (Approve.instance_eq _ (.refl _)))

/-- The loaded approval call from any admitted caller heap. -/
theorem approve_every_of_heapOK (ops : ApproveAssembly Sol.Main.program) (laws : ExclusionLaws Sol.Main.program)
    (spender amount : Word) (h : Heap) (hp : heapOK h) :
    let args := [addressValue spender, uintValue amount]
    let after : Heap := ⟨h.cells ++ freshCells (invokeBody Sol.Main.program approveBody [] args) h,
      afterApprove h.evm (Evm.caller h.evm) spender amount⟩
    BodyInvokes Sol.Main.program approveBody [] h args (.bool true) after ∧
      (∀ v k, BodyInvokes Sol.Main.program approveBody [] h args v k → v = .bool true ∧ k = after) ∧
      (∀ reason k, ¬ BodyFaults Sol.Main.program approveBody [] h args reason k) := by
  have outcome := approve_law (.refl _) ops spender amount h
  rw [applyFunction_of_instance (Approve.instance_eq _ (.refl _))] at outcome
  have found := EvalM.returns_iff_outcome.mpr outcome
  exact ⟨invokeBody_invokes found, invokeBody_returns_every mainFaultCatalog laws approveFrame rfl hp found⟩

/-- At external entry, the result includes the private cells allocated during approval. -/
theorem approve_every (ops : ApproveAssembly Sol.Main.program) (laws : ExclusionLaws Sol.Main.program)
    (spender amount : Word) (s : Evm.State) :
    let entry : Heap := ⟨[], s⟩
    let args := [addressValue spender, uintValue amount]
    let after : Heap := ⟨freshCells (invokeBody Sol.Main.program approveBody [] args) entry,
      afterApprove s (Evm.caller s) spender amount⟩
    BodyInvokes Sol.Main.program approveBody [] entry args (.bool true) after ∧
      (∀ v k, BodyInvokes Sol.Main.program approveBody [] entry args v k → v = .bool true ∧ k = after) ∧
      (∀ reason k, ¬ BodyFaults Sol.Main.program approveBody [] entry args reason k) :=
  returns_every_entry mainFaultCatalog laws approveFrame rfl
    (approve_returns (.refl _) ops _ spender amount s rfl)

end Solcore.Prove.Determinism.Test
