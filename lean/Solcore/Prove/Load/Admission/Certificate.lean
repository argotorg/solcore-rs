import Solcore.Prove.Load.Lookup
import Solcore.Prove.Determinism.FaultAdmission

/-! Fault admission for loaded bodies and for extensions of a certified catalog. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Frontend.SourceInference SourceSemantics Determinism

local instance : FormAdmission := .withFaults

/-- The loaded numbering supplies both uniqueness checks in a body's admission. -/
theorem Numbered.faultDefinitionOK (body : BodyDefinition)
    (numbered : Numbered body.solvedRequirements body.source)
    (forms : body.source.nodes.all nodeOK) : definitionOK body := by
  apply definitionOK_iff.mpr
  refine ⟨sourceOK_iff.mpr ⟨?_, List.all_eq_true.mp forms⟩, ?_⟩
  · change (body.source.nodes.map Node.occurrenceId).Nodup
    rw [numbered.nodes]
    exact nodup_range_map _ (fun _ _ h => by injection h) _
  · rw [numbered.ledger]
    exact nodup_range_map _ (fun _ _ h => by injection h) _

abbrev CheckedBody := {body : BodyDefinition // @definitionOK .withFaults body = true}

def faultFormsOK (source : TypedSource) : Bool := source.nodes.all nodeOK

def checkedBody (body : BodyDefinition) (numbered : Numbered body.solvedRequirements body.source)
    (forms : faultFormsOK body.source) : CheckedBody :=
  ⟨body, numbered.faultDefinitionOK body forms⟩

def catalogBodyList (p : Program) : List BodyDefinition :=
  p.functions.map (·.body) ++ p.methods.map (·.body)

/-- Package the per-body proofs in catalog order. The equality only compares references
to the named definitions, so a library can supply it by reflexivity. -/
theorem catalogBodiesOK_of_checked (p : Program) (checked : List CheckedBody)
    (entries : catalogBodyList p = checked.map Subtype.val) : catalogBodiesOK p := by
  have allChecked : (catalogBodyList p).all definitionOK := by
    rw [entries, List.all_eq_true]
    intro b mem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    exact c.property
  simpa only [catalogBodiesOK, catalogBodyList, List.all_append, List.all_map,
    Function.comp_def] using allChecked

theorem faultCatalog_of_bodies (p : Program) (distinct : ProgramDistinct p)
    (bodies : catalogBodiesOK p) : FaultCatalog p :=
  ⟨bodies, distinct.definitions, distinct.traits⟩

/-- Admission of a loaded prefix is sufficient for every body before the extension. -/
theorem faultCatalog_extend (base own : Program) (prefixOK : FaultCatalog base)
    (distinct : ProgramDistinct (base.extend own)) (suffixOK : catalogBodiesOK own) :
    FaultCatalog (base.extend own) := by
  apply faultCatalog_of_bodies _ distinct
  obtain ⟨bf, bm⟩ := Bool.and_eq_true_iff.mp prefixOK.bodies
  obtain ⟨ofn, om⟩ := Bool.and_eq_true_iff.mp suffixOK
  simp only [catalogBodiesOK, Program.extend, List.all_append, bf, bm, ofn, om, Bool.and_self]

end Solcore.Prove.Load
