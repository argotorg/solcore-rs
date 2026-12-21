import Solcore.Frontend.FullSource.Evidence
import Solcore.SourceSemantics.TraitResolutionSoundness

namespace Solcore.Frontend.FullSourceEvidence
open SourceSemantics TypedTraitResolution

private def semantic : Evidence → TraitEvidence
  | .byAssumption g => .assumption g
  | .byImpl g i cs => .implementation g i (cs.map semantic)

private theorem pointwise (xs : List α) (f : α → β) (g : α → γ) (rel : β → γ → Prop)
    (all : ∀ x ∈ xs, rel (f x) (g x)) : Forall₂ rel (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (all _ (.head _)) (ih (fun y hy => all y (.tail _ hy)))

theorem Valid.sound {rules given} {e : Evidence} (h : Valid rules given e) :
    ImplementationEvidenceRepresents e (semantic e) ∧ EvidenceValid given rules e.goal (semantic e) := by
  induction h with
  | given mem => simp only [semantic, TraitResolution.Evidence.goal]; exact ⟨.byAssumption, .assumption mem⟩
  | @impl rule g sub cs mem cert _ ih =>
    simp only [semantic, TraitResolution.Evidence.goal]
    refine ⟨.byImpl ?_, .implementation mem rfl (TraitResolutionSoundness.headMatchCertificate_sound cert) ?_⟩
    · simpa using pointwise cs id semantic ImplementationEvidenceRepresents (fun x hx => (ih x hx).1)
    · exact pointwise cs _ semantic (EvidenceValid given rules) (fun x hx => (ih x hx).2)

theorem Valid.retained {rules given} {e : Evidence} (h : Valid rules given e) :
    RetainedEvidenceValid given rules e.goal (.implementation e) :=
  .intro (.implementation h.sound.1) h.sound.2

end Solcore.Frontend.FullSourceEvidence
