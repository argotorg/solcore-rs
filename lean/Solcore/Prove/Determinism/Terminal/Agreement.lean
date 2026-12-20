import Solcore.Prove.Determinism.Terminal.Expressions
import Solcore.Prove.Determinism.Terminal.Sequencing

namespace Solcore.Prove.Determinism
namespace Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Lean.Order
private local instance agreementPolicy : FormAdmission := .withFaults

private abbrev At (property : Heap → SemanticFault → Heap → Prop) (action : EvalM α) :=
  ∀ {h r k}, action.Faults h r k → property h r k

private theorem admissible_at (property : Heap → SemanticFault → Heap → Prop) :
    admissible (At (α := α) property) :=
  admissible_pi _ fun h => admissible_pi _ fun r => admissible_pi _ fun k =>
    admissible_outcome_at (property h r k) h (.error (.fault r)) k

private theorem admissible₂ {α β γ : Type} (p : α → β → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (f : α → β → EvalM γ) => ∀ x y, At (p x y) (f x y)) :=
  admissible_pi _ fun x => admissible_apply (fun _ (g : β → EvalM γ) => ∀ y, At (p x y) (g y)) x
    (admissible_pi _ fun y => admissible_apply (fun _ (act : EvalM γ) => At (p x y) act) y (admissible_at _))

private theorem admissible₃ {α β γ δ : Type} (p : α → β → γ → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (f : α → β → γ → EvalM δ) => ∀ x y z, At (p x y z) (f x y z)) :=
  admissible_pi _ fun x => admissible_apply (fun _ (g : β → γ → EvalM δ) => ∀ y z, At (p x y z) (g y z)) x
    (admissible₂ (p x))

private theorem admissible₄ {α β γ δ ε : Type} (p : α → β → γ → δ → Heap → SemanticFault → Heap → Prop) :
    admissible (fun (f : α → β → γ → δ → EvalM ε) => ∀ x y z w, At (p x y z w) (f x y z w)) :=
  admissible_pi _ fun x => admissible_apply (fun _ (g : β → γ → δ → EvalM ε) => ∀ y z w, At (p x y z w) (g y z w)) x
    (admissible₃ (p x))

private abbrev ExpressionLaw f := ExpressionSound f ∧ ∀ fr i, ExprExact fr i (f fr i)
private abbrev ExpressionFormLaw f := FormSound f ∧ ∀ fr ids form, FormExact fr ids form (f fr ids form)
private abbrev InvokeLaw f := BodySound f ∧ ∀ p b d vs, BodyExact p b d vs (f p b d vs)
private abbrev FunctionBlockLaw f := FunctionStatementsSound f ∧ ∀ fr ids, FnExact fr ids (f fr ids)
private abbrev StatementLaw f := StatementSound f ∧ ∀ fr i, StmtExact fr i (f fr i)
private abbrev LoopLaw f := LoopSound f ∧ ∀ fr e ps bs, LoopExact fr e ps bs (f fr e ps bs)
private abbrev AllStatementsLaw f := StatementsSound f ∧ ∀ fr is, StmtsExact fr is (f fr is)
private abbrev AllArgumentsLaw f := ExpressionsSound f ∧ ∀ fr es, ArgsExact fr es (f fr es)

private theorem body_agrees : InvokeLaw invokeBody :=
  invokeBody.fixpoint_induct ExpressionLaw ExpressionFormLaw FunctionBlockLaw StatementLaw LoopLaw
      AllStatementsLaw InvokeLaw AllArgumentsLaw
    (admissible_and _ _ (admissible_sound₂ _ _) (admissible₂ _))
    (admissible_and _ _ (admissible_sound₃ _ _) (admissible₃ _))
    (admissible_and _ _ (admissible_sound₂ _ _) (admissible₂ _))
    (admissible_and _ _ (admissible_sound₂ _ _) (admissible₂ _))
    (admissible_and _ _ (admissible_sound₄ _ _) (admissible₄ _))
    (admissible_and _ _ (admissible_sound₂ _ _) (admissible₂ _))
    (admissible_and _ _ (admissible_sound₄ _ _) (admissible₄ _))
    (admissible_and _ _ (admissible_sound₂ _ _) (admissible₂ _))
    (fun _ f => ⟨expressionStep_sound f.1, fun _ _ => expressionStep_exact f.1 f.2⟩)
    (fun _ _ _ _ x fn b xs => ⟨formStep_sound x.1 xs.1 b.1 fn.1,
      fun _ _ _ => formStep_exact x.1 xs.1 x.2 xs.2 b.2 fun _ _ _ => closureStep_exact fn.1 fn.2⟩)
    (fun _ _ _ x fn s => ⟨functionStatementsStep_sound x.1 fn.1 s.1,
      fun _ _ => functionStatementsStep_exact s.1 x.2 s.2 fn.2⟩)
    (fun _ _ _ x l ss => ⟨statementStep_sound x.1 ss.1 l.1,
      fun _ _ => statementStep_exact x.1 x.2 ss.2 l.2⟩)
    (fun _ _ _ x l ss => ⟨loopStep_sound_all x.1 ss.1 l.1,
      fun fr e ps bs => loopStep_exact x.1 ss.1 x.2 ss.2 (l.2 fr e ps bs)⟩)
    (fun _ _ s ss => ⟨statementsStep_sound s.1 ss.1, fun _ _ => statementsStep_exact s.1 s.2 ss.2⟩)
    (fun _ fn => ⟨bodyStep_sound fn.1, fun _ _ _ _ => bodyStep_exact fn.1 fn.2⟩)
    (fun _ _ x xs => ⟨fun fr ids => expressionsStep_sound (x.1 fr) (xs.1 fr) ids,
      fun _ _ => expressionsStep_exact x.1 x.2 xs.2⟩)

end Terminal

open SourceSemantics SourceSemantics.Dynamic Eval
private local instance entryAgreementPolicy : FormAdmission := .withFaults

/-- Every source fault from a heap at which the evaluator reported a fault agrees on both
the reason and the complete final heap. A refusal supplies no such witness. -/
theorem invokeBody_faults_every (cat : FaultCatalog p) (frame : FrameAdmitted p b.context b.source)
    (argsOK : valuesOK args) (hp : heapOK h) (found : (invokeBody p b d args).Faults h r k)
    {why after} (other : BodyFaults p b d h args why after) : why = r ∧ after = k := by
  obtain ⟨reason, heap⟩ := Terminal.body_agrees.2 _ _ _ _ found cat frame argsOK hp other
  exact ⟨reason.symm, heap.symm⟩

end Solcore.Prove.Determinism
