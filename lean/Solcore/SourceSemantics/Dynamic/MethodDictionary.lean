import Solcore.SourceSemantics.Program
import Solcore.SourceSemantics.Dynamic.Evidence
import Solcore.SourceSemantics.TraitResolutionSoundness

/-! The evidence designated at each position of an implementation method's dictionary. -/
namespace Solcore.SourceSemantics
open Frontend Frontend.SourceInference TypeSystem

namespace MethodEvidence
/-- The independent evidence carrier retains all goals, implementation IDs,
order and recursive premises. This function traverses metadata only. -/
def evidence : TypedTraitResolution.Evidence → TraitEvidence
  | .byImpl goal implementation premises => .implementation goal implementation (premises.map evidence)
  | .byAssumption goal => .assumption goal

theorem evidence_represents (retained : TypedTraitResolution.Evidence) :
    ImplementationEvidenceRepresents retained (evidence retained) := by
  induction retained using TraitResolution.Evidence.rec
    (motive_2 := fun entries => Forall₂ ImplementationEvidenceRepresents entries (entries.map evidence)) with
  | byImpl goal implementation premises ih => simpa only [evidence] using (ImplementationEvidenceRepresents.byImpl (goal := goal) (implId := implementation) ih)
  | byAssumption goal => simpa only [evidence] using (ImplementationEvidenceRepresents.byAssumption (goal := goal))
  | nil => exact .nil
  | cons head rest headIH restIH => exact .cons headIH restIH

end MethodEvidence

namespace Dynamic.MethodDictionary

def children : TraitEvidence → List TraitEvidence
  | .implementation _ _ ps => ps
  | .assumption _ => []

def rows (trees : List TraitEvidence) : EvidenceEnvironment := trees.map fun t => (t.goal, t)

def headerGoals (trait : ProgramTraitSignature) (impl : ProgramImplementationSignature)
    (sub : ParameterSubstitution) : List ProgramPredicate :=
  (trait.wherePredicates.map (ProgramPredicate.applyParameters
    (trait.parameters.zip (impl.head.subject :: impl.head.arguments)))).map (ProgramPredicate.applyParameters sub)

/-- The native materializer retains a closed implementation proof from its own resolver. -/
def nativeHeader? (rules : List ProgramImplRule) (goal : ProgramPredicate) : Option TraitEvidence := do
  let .success raw := (TypedTraitResolution.resolve rules 32 goal).outcome | none
  let .byImpl stated _ _ := raw | none
  guard (stated = goal)
  return MethodEvidence.evidence raw

def headerSource? (recipe : MethodHeaderRecipe) (rules : List ProgramImplRule)
    (goals : List ProgramPredicate) (premises : List TraitEvidence) : Option (List TraitEvidence) :=
  match recipe with
  | .primarySuffix => some (premises.drop (premises.length - goals.length))
  | .native pinned => do
      guard (pinned <+: rules)
      goals.mapM (nativeHeader? pinned)

def headers? (recipe : MethodHeaderRecipe) (rules : List ProgramImplRule)
    (goals : List ProgramPredicate) (premises : List TraitEvidence) : Option (List TraitEvidence) := do
  let trees ← headerSource? recipe rules goals premises
  guard (trees.map TraitEvidence.goal = goals)
  return trees

/-- For each declared goal take the first supplied proof after specialization. -/
def declared? (goals : List ProgramPredicate) (dispatch impl : EvidenceEnvironment) :
    Option EvidenceEnvironment :=
  goals.mapM fun goal => (dispatch ++ impl).find? (fun entry => decide (entry.1 = goal))

def method? (rules : List ProgramImplRule) (recipe : MethodHeaderRecipe)
    (trait : ProgramTraitSignature) (impl : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) (sub : ParameterSubstitution)
    (premises : List TraitEvidence) (dispatch : EvidenceEnvironment) : Option EvidenceEnvironment := do
  let header ← headers? recipe rules (headerGoals trait impl sub) premises
  guard (premises.map TraitEvidence.goal = impl.wherePredicates.map (ProgramPredicate.applyParameters sub))
  let own ← declared? (method.wherePredicates.map (ProgramPredicate.applyParameters sub)) dispatch (rows premises)
  return rows header ++ rows premises ++ own

def integer? (method : ProgramImplMethodSignature) (sub : ParameterSubstitution)
    (premises : List TraitEvidence) : Option EvidenceEnvironment := do
  let own ← declared? (method.wherePredicates.map (ProgramPredicate.applyParameters sub)) [] (rows premises)
  return rows premises ++ own

/-- The primary's ordered goals fix the implementation part of the body's substitution.
The method's own type arguments only enter the full substitution. -/
structure Designated (p : Program) (definition : MethodDefinition) (tr : ProgramTraitSignature)
    (i : ProgramImplementationSignature) (m : ProgramImplMethodSignature)
    (sub full : ParameterSubstitution) (primary : TraitEvidence) (dispatch callee : EvidenceEnvironment) : Prop where
  where_goals : i.wherePredicates.map (ProgramPredicate.applyParameters sub) = (children primary).map TraitEvidence.goal
  dictionary : method? p.signatures.resolutionRules definition.headerRecipe tr i m full (children primary) dispatch = some callee

structure IntegerDesignated (i : ProgramImplementationSignature) (m : ProgramImplMethodSignature)
    (sub : ParameterSubstitution) (primary : TraitEvidence) (callee : EvidenceEnvironment) : Prop where
  where_goals : i.wherePredicates.map (ProgramPredicate.applyParameters sub) = (children primary).map TraitEvidence.goal
  dictionary : integer? m sub (children primary) = some callee

end Dynamic.MethodDictionary
end Solcore.SourceSemantics
