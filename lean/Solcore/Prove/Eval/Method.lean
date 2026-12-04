import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static

/-!
# Method selection

The method that a call's primary requirement selects, as a function. Main declarations:
`selectMethod?`, which gives the instance of the method's body and the dictionary it runs
under, and `selectMethod?_sound`: the result satisfies `MethodSelected`.

The steps are the premises of `MethodSelected.intro`. The primary requirement's evidence is
closed with the caller's dictionary and names an implementation; the catalog gives that
implementation, the goal's trait, the implementation's method of the call's name and its
definition (`methodEntry?`); matching the implementation's head against the goal, and its
`where` predicates against the goals of the evidence's premises for a parameter that the
head does not name, gives the substitution of its parameters
(`implementationSubstitution?`); the call's other requirements
produce the evidence of the method's own predicates; and each assumption of the body gets
its entry from that evidence, from the premises of the primary's, or from the caller
(`assemble?`).

First candidates, each in a function of its own: `findImplementation?`, `findTrait?`,
`findMethod?`, `findMethodDefinition?` (the first of a list with an identity or a name),
`originate?` (the first subtree of the first root that proves an assumption, and the
caller's entry where no root has one), and `matchPremises` of `Evidence` (the first premise
that gives a replacement for a parameter outside the head).
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The catalog's entries -/

/-- The first implementation of an identity. -/
def findImplementation? (program : SourceSemantics.Program) (id : Resolved.DeclarationId) :
    Option ProgramImplementationSignature :=
  program.signatures.implementations.find? fun implementation => implementation.id = id

/-- The first trait of an identity. -/
def findTrait? (program : SourceSemantics.Program) (id : Resolved.DeclarationId) :
    Option ProgramTraitSignature :=
  program.signatures.traits.find? fun trait => trait.id = id

/-- The first method of a name in an implementation. -/
def findMethod? (implementation : ProgramImplementationSignature) (name : String) :
    Option ProgramImplMethodSignature :=
  implementation.methods.find? fun method => method.name = name

/-- The first definition of a method's identity. -/
def findMethodDefinition? (program : SourceSemantics.Program) (id : ProgramImplMethodId) :
    Option MethodDefinition :=
  program.methods.find? fun definition => definition.id = id

/-- What the selection of a method reads in the catalog. -/
structure MethodEntry where
  implementation : ProgramImplementationSignature
  trait : ProgramTraitSignature
  method : ProgramImplMethodSignature
  definition : MethodDefinition

/-- The entry of the method of a name in the implementation of an identity, for a goal of a
declared trait. -/
def methodEntry? (program : SourceSemantics.Program) (goal : ProgramPredicate)
    (implementationId : Resolved.DeclarationId) (methodName : String) : Option MethodEntry :=
  match goal.trait with
  | .declaration traitId =>
      match findImplementation? program implementationId, findTrait? program traitId with
      | some implementation, some trait =>
          match findMethod? implementation methodName with
          | some method =>
              match findMethodDefinition? program method.id with
              | some definition => some ⟨implementation, trait, method, definition⟩
              | none => none
          | none => none
      | _, _ => none
  | .builtin _ => none

/-- What `methodEntry?` establishes of its result. -/
structure MethodEntry.Found (program : SourceSemantics.Program) (goal : ProgramPredicate)
    (implementationId : Resolved.DeclarationId) (methodName : String)
    (entry : MethodEntry) : Prop where
  implementation_mem : entry.implementation ∈ program.signatures.implementations
  implementation_id : entry.implementation.id = implementationId
  trait_mem : entry.trait ∈ program.signatures.traits
  goal_trait : goal.trait = .declaration entry.trait.id
  method_mem : entry.method ∈ entry.implementation.methods
  method_name : entry.method.name = methodName
  definition_mem : entry.definition ∈ program.methods
  definition_id : entry.definition.id = entry.method.id

theorem methodEntry?_sound {program : SourceSemantics.Program} {goal : ProgramPredicate}
    {implementationId : Resolved.DeclarationId} {methodName : String} {entry : MethodEntry}
    (found : methodEntry? program goal implementationId methodName = some entry) :
    entry.Found program goal implementationId methodName := by
  unfold methodEntry? at found
  split at found
  · next traitId goalTrait =>
      split at found
      · next implementation trait implementationFound traitFound =>
          split at found
          · next method methodFound =>
              split at found
              · next definition definitionFound =>
                  cases found
                  have sameImplementation := List.find?_some implementationFound
                  have sameTrait := List.find?_some traitFound
                  have sameName := List.find?_some methodFound
                  have sameMethod := List.find?_some definitionFound
                  simp only [decide_eq_true_eq] at sameImplementation sameTrait sameName sameMethod
                  exact
                    { implementation_mem := List.mem_of_find?_eq_some implementationFound
                      implementation_id := sameImplementation
                      trait_mem := List.mem_of_find?_eq_some traitFound
                      goal_trait := by rw [goalTrait, sameTrait]
                      method_mem := List.mem_of_find?_eq_some methodFound
                      method_name := sameName
                      definition_mem := List.mem_of_find?_eq_some definitionFound
                      definition_id := sameMethod }
              · cases found
          · cases found
      · cases found
  · cases found

/-! ## The substitution of an implementation's parameters -/

/-- The substitution of an implementation's parameters at which its head is the goal, in the
order of the parameters: matching the head against the goal, and then the `where` predicates
against the goals of the evidence's premises, proposes it, and it is tested. -/
def implementationSubstitution? (implementation : ProgramImplementationSignature)
    (goal : ProgramPredicate) (premiseGoals : List ProgramPredicate) :
    Option TypeSystem.ParameterSubstitution :=
  match matchPredicate implementation.head goal ⟨[], []⟩ with
  | none => none
  | some headBound =>
      let bound := matchPremises implementation.wherePredicates premiseGoals headBound
      let substitution := implementation.parameters.filterMap fun parameter =>
        (TypeSystem.ParameterSubstitution.lookup? bound.parameters parameter).map
          fun replacement => (parameter, replacement)
      if substitution.map Prod.fst = implementation.parameters ∧
          SourceSemantics.ParameterSubstitution.Exact substitution implementation.parameters ∧
          ProgramPredicate.applyParameters substitution implementation.head = goal then
        some substitution
      else none

theorem implementationSubstitution?_sound {implementation : ProgramImplementationSignature}
    {goal : ProgramPredicate} {premiseGoals : List ProgramPredicate}
    {substitution : TypeSystem.ParameterSubstitution}
    (found : implementationSubstitution? implementation goal premiseGoals =
      some substitution) :
    ImplementationHeadDetermines implementation goal substitution := by
  unfold implementationSubstitution? at found
  split at found
  · cases found
  · simp only at found
    split at found
    · next accepted =>
        cases found
        exact accepted
    · cases found

/-! ## The instance of a method's body -/

/-- The instance of an implementation method's body at a substitution of the implementation's
parameters and the method's own: the definition's context, source and result type under it,
as `TraitMethodInstantiates` has them. -/
def methodBodyInstance (program : SourceSemantics.Program) (entry : MethodEntry)
    (substitution : TypeSystem.ParameterSubstitution) : BodyInstance where
  context :=
    declarationContext program.signatures entry.definition.body.owner []
      ((methodAssumptions entry.trait entry.implementation entry.method).map
        (ProgramPredicate.applyParameters substitution))
      (entry.definition.body.solvedRequirements.map
        (StructuralSubstitution.applySolvedRequirement substitution))
  source := StructuralSubstitution.applyTypedSource substitution entry.definition.body.source
  resultType := substitution.apply entry.definition.body.resultType

/-- The method dictionary has an entry for each of these assumptions, in order,
including repeated predicates. The trait's parameters are instantiated at the impl head. -/
theorem methodBodyInstance_assumptions (program : SourceSemantics.Program) (entry : MethodEntry)
    (substitution : TypeSystem.ParameterSubstitution) :
    (methodBodyInstance program entry substitution).context.assumptions =
      ((entry.trait.wherePredicates.map (ProgramPredicate.applyParameters
          (entry.trait.parameters.zip
            (entry.implementation.head.subject :: entry.implementation.head.arguments)))) ++
        entry.implementation.wherePredicates ++ entry.method.wherePredicates).map
          (ProgramPredicate.applyParameters substitution) := rfl

/-- Whether an entry's parts belong together and the substitution is one of its method. -/
def entryAccepted (program : SourceSemantics.Program) (goal : ProgramPredicate)
    (entry : MethodEntry) (substitution : TypeSystem.ParameterSubstitution) : Bool :=
  decide (goal.trait = entry.implementation.head.trait) &&
  decide (entry.method.traitMethod.trait = entry.trait.id) &&
  decide (entry.definition.body.owner = entry.implementation.id) &&
  decide (SourceSemantics.ParameterSubstitution.Exact substitution
    (entry.implementation.parameters ++ entry.method.typeParameters)) &&
  rangeWellFormed (Context.ofSignatures program.signatures) substitution

/-! ## The dictionary of a method's body -/

mutual

/-- The first subtree of an evidence tree that proves a goal, the tree itself before its
premises. -/
def findSubtree? (goal : ProgramPredicate) : TraitEvidence → Option TraitEvidence
  | .assumption proved => if proved = goal then some (.assumption proved) else none
  | .implementation proved implId premises =>
      if proved = goal then some (.implementation proved implId premises)
      else findSubtrees? goal premises
termination_by structural evidence => evidence

/-- `findSubtree?` in the first tree of a list that has one. -/
def findSubtrees? (goal : ProgramPredicate) : List TraitEvidence → Option TraitEvidence
  | [] => none
  | evidence :: rest =>
      match findSubtree? goal evidence with
      | some found => some found
      | none => findSubtrees? goal rest
termination_by structural evidences => evidences

end

mutual

theorem findSubtree?_sound {goal : ProgramPredicate} :
    ∀ (root : TraitEvidence) {evidence : TraitEvidence},
      findSubtree? goal root = some evidence →
        EvidenceSubtree root evidence ∧ evidence.goal = goal
  | .assumption proved, evidence, found => by
      rw [findSubtree?] at found
      split at found
      · next same =>
          cases found
          exact ⟨.self _, same⟩
      · cases found
  | .implementation proved implId premises, evidence, found => by
      rw [findSubtree?] at found
      split at found
      · next same =>
          cases found
          exact ⟨.self _, same⟩
      · obtain ⟨premise, member, subtree, proves⟩ := findSubtrees?_sound premises found
        exact ⟨.premise member subtree, proves⟩

theorem findSubtrees?_sound {goal : ProgramPredicate} :
    ∀ (roots : List TraitEvidence) {evidence : TraitEvidence},
      findSubtrees? goal roots = some evidence →
        ∃ root, root ∈ roots ∧ EvidenceSubtree root evidence ∧ evidence.goal = goal
  | [], _, found => by
      rw [findSubtrees?] at found
      cases found
  | root :: rest, evidence, found => by
      rw [findSubtrees?] at found
      split at found
      · next first here =>
          cases found
          obtain ⟨subtree, proves⟩ := findSubtree?_sound root here
          exact ⟨root, List.mem_cons_self, subtree, proves⟩
      · obtain ⟨other, member, subtree, proves⟩ := findSubtrees?_sound rest found
        exact ⟨other, List.mem_cons_of_mem _ member, subtree, proves⟩

end

/-- The origin of the entry of a dictionary for a goal: the first subtree of the first root
that proves it, and the caller's entry where no root has one. -/
def originate? (caller : EvidenceEnvironment) (roots : List TraitEvidence)
    (goal : ProgramPredicate) : Option TraitEvidence :=
  match findSubtrees? goal roots with
  | some evidence => some evidence
  | none => lookupEvidence? caller goal

theorem originate?_sound {caller : EvidenceEnvironment} {roots : List TraitEvidence}
    {goal : ProgramPredicate} {evidence : TraitEvidence}
    (found : originate? caller roots goal = some evidence) :
    EvidenceEntryOriginates caller roots goal evidence := by
  unfold originate? at found
  split at found
  · next subtree inRoots =>
      cases found
      obtain ⟨root, member, contains, proves⟩ := findSubtrees?_sound roots inRoots
      exact .root member contains proves
  · exact .caller (lookupEvidence?_sound found)

/-- The dictionary of a body from the caller's and the roots of a call, with an entry for
each of the body's assumptions in their order. -/
def assemble? (caller : EvidenceEnvironment) (roots : List TraitEvidence) :
    List ProgramPredicate → Option EvidenceEnvironment
  | [] => some []
  | goal :: goals =>
      match originate? caller roots goal, assemble? caller roots goals with
      | some evidence, some environment => some ((goal, evidence) :: environment)
      | _, _ => none

theorem assemble?_sound {caller : EvidenceEnvironment} {roots : List TraitEvidence} :
    ∀ {goals : List ProgramPredicate} {environment : EvidenceEnvironment},
      assemble? caller roots goals = some environment →
        EvidenceEnvironment.AssembledFrom caller roots goals environment
  | [], _, found => by
      cases found
      exact .nil
  | goal :: goals, _, found => by
      rw [assemble?] at found
      split at found
      · next evidence environment head tail =>
          cases found
          exact .cons (originate?_sound head) (assemble?_sound tail)
      · cases found

/-! ## Selection -/

/-- The instance and the dictionary of a catalog entry's method, for a goal that the closed
evidence of a call's primary requirement proves and the call's other requirements. -/
def selectEntry? (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (callerEvidence : EvidenceEnvironment) (methodArguments : List TypeSystem.Ty)
    (methodRequirements : List RequirementId) (goal : ProgramPredicate)
    (closedEvidence : TraitEvidence) (premiseGoals : List ProgramPredicate)
    (entry : MethodEntry) : Option (BodyInstance × EvidenceEnvironment) :=
  match implementationSubstitution? entry.implementation goal premiseGoals with
  | none => none
  | some headSubstitution =>
      let substitution := methodInstantiation headSubstitution entry.method methodArguments
      let bodyInstance := methodBodyInstance program entry substitution
      match produceEnvironment? context callerEvidence methodRequirements
          ((dispatchPredicates entry.trait entry.implementation entry.method).map
            (ProgramPredicate.applyParameters substitution)) with
      | none => none
      | some methodEvidence =>
          match assemble? callerEvidence (closedEvidence :: methodEvidence.map Prod.snd)
              ((methodAssumptions entry.trait entry.implementation entry.method).map
                (ProgramPredicate.applyParameters substitution)) with
          | none => none
          | some calleeEvidence =>
              if entryAccepted program goal entry substitution = true ∧
                  evidenceCovers bodyInstance.context calleeEvidence = true then
                some (bodyInstance, calleeEvidence)
              else none

/-- The instance of the body of the method that a call's owned requirements select, and the
dictionary it runs under: the first requirement is the primary one, whose closed evidence
names the implementation, and the others prove the method's own predicates. -/
def selectMethod? (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (callerEvidence : EvidenceEnvironment) (methodName : String)
    (methodArguments : List TypeSystem.Ty) :
    List RequirementId → Option (BodyInstance × EvidenceEnvironment)
  | [] => none
  | primary :: methodRequirements =>
      match findRequirement? context primary with
      | none => none
      | some requirement =>
          match produceEvidence? context callerEvidence primary requirement.predicate with
          | some (.implementation goal (.declaration implementationId) premises) =>
              match methodEntry? program goal implementationId methodName with
              | some entry =>
                  selectEntry? program context callerEvidence methodArguments
                    methodRequirements goal
                    (.implementation goal (.declaration implementationId) premises)
                    (premises.map TraitEvidence.goal) entry
              | none => none
          | _ => none

/-- Discharge the catalog lookup once per entry. Each call site then rewrites selection
using its primary ledger row and the closed evidence that points to that entry. -/
theorem selectMethod?_of_entry {program context caller methodName methodArguments primary
    methodRequirements requirement goal implementationId premises entry}
    (row : findRequirement? context primary = some requirement)
    (produced : produceEvidence? context caller primary requirement.predicate =
      some (.implementation goal (.declaration implementationId) premises))
    (indexed : methodEntry? program goal implementationId methodName = some entry) :
    selectMethod? program context caller methodName methodArguments
        (primary :: methodRequirements) =
      selectEntry? program context caller methodArguments methodRequirements goal
        (.implementation goal (.declaration implementationId) premises)
        (premises.map TraitEvidence.goal) entry := by
  simp only [selectMethod?, row, produced, indexed]

/-- Rewrite the remaining entry-local selection with the substitution, dictionary and tests
of that specialization. The instance may still be parameterized by the program. -/
theorem selectEntry?_of_facts {program context caller args requirements goal closed premises
    entry head methodEvidence calleeEvidence}
    (matched : implementationSubstitution? entry.implementation goal premises = some head)
    (produced : produceEnvironment? context caller requirements
       ((dispatchPredicates entry.trait entry.implementation entry.method).map
         (ProgramPredicate.applyParameters (methodInstantiation head entry.method args))) = some methodEvidence)
    (assembled : assemble? caller (closed :: methodEvidence.map Prod.snd)
       ((methodAssumptions entry.trait entry.implementation entry.method).map
         (ProgramPredicate.applyParameters (methodInstantiation head entry.method args))) = some calleeEvidence)
    (accepted : entryAccepted program goal entry (methodInstantiation head entry.method args) = true)
    (covered : evidenceCovers
      (methodBodyInstance program entry (methodInstantiation head entry.method args)).context
      calleeEvidence = true) :
    selectEntry? program context caller args requirements goal closed premises entry =
      some (methodBodyInstance program entry (methodInstantiation head entry.method args),
        calleeEvidence) := by
  simp only [selectEntry?, matched, produced, assembled, accepted, covered, and_self, if_true]

theorem selectMethod?_sound {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {callerEvidence calleeEvidence : EvidenceEnvironment}
    {methodName : String} {methodArguments : List TypeSystem.Ty} {owned : List RequirementId}
    {bodyInstance : BodyInstance}
    (found : selectMethod? program context callerEvidence methodName methodArguments owned =
      some (bodyInstance, calleeEvidence)) :
    ∃ traitName, MethodSelected program context callerEvidence traitName methodName
      methodArguments owned bodyInstance calleeEvidence := by
  cases owned with
  | nil => cases found
  | cons primary methodRequirements =>
      rw [selectMethod?] at found
      split at found
      · cases found
      · next requirement requirementFound =>
          split at found
          · next goal implementationId premises produced =>
              split at found
              · next entry entryFound =>
                  have produces := produceEvidence?_sound produced
                  have goalEq : goal = requirement.predicate := produces.evidence_goal_eq
                  rw [← goalEq] at produces
                  have catalog := methodEntry?_sound entryFound
                  have sameImplementation := catalog.implementation_id
                  subst sameImplementation
                  unfold selectEntry? at found
                  split at found
                  · cases found
                  · next headSubstitution headFound =>
                      simp only at found
                      split at found
                      · cases found
                      · next methodEvidence methodProduced =>
                          split at found
                          · cases found
                          · next assembled assembledFound =>
                              split at found
                              · next accepted =>
                                  cases found
                                  obtain ⟨entryTests, covers⟩ := accepted
                                  unfold entryAccepted at entryTests
                                  simp only [Bool.and_eq_true, decide_eq_true_eq] at entryTests
                                  obtain ⟨⟨⟨⟨headTrait, methodOwner⟩, owner⟩, exact⟩, range⟩ :=
                                    entryTests
                                  refine ⟨entry.trait.name, .intro
                                    (primary := primary) (goal := goal)
                                    (implementation := entry.implementation)
                                    (method := entry.method) (trait := entry.trait)
                                    (definition := entry.definition)
                                    (substitution := headSubstitution)
                                    (.intro produces
                                      (.source catalog.implementation_mem headTrait
                                        catalog.method_mem catalog.method_name
                                        catalog.definition_mem catalog.definition_id))
                                    ⟨premises, rfl⟩
                                    catalog.implementation_mem catalog.trait_mem rfl
                                    catalog.goal_trait
                                    (implementationSubstitution?_sound headFound)
                                    catalog.method_mem catalog.method_name methodOwner
                                    (produceEnvironment?_sound methodProduced)
                                    (.intro catalog.implementation_mem catalog.method_mem
                                      catalog.trait_mem methodOwner catalog.definition_mem
                                      catalog.definition_id owner exact
                                      (rangeWellFormed_sound range) rfl rfl rfl)
                                    (assemble?_sound assembledFound)
                                    (evidenceCovers_sound covers)⟩
                              · cases found
              · cases found
          · cases found

end Solcore.Prove.Eval
