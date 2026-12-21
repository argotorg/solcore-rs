import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Static

/-!
# Method selection

The method that a call's primary requirement selects, as a function. Main declarations:
`selectMethod?`, which gives the instance of the method's body and the dictionary it runs
under, and `selectMethod?_sound`: the result satisfies `MethodSelected`. For a literal at a
program's type, `selectFromInteger?` gives the body of the `fromInteger` its requirement selects,
and `selectFromInteger?_sound` that it satisfies `FromIntegerMethodSelected`.

The primary evidence names the implementation and supplies its ordered children.
The head and child goals determine the implementation substitution. The remaining
requirements produce the dispatch rows. The cataloged header recipe and those
rows supply the designated entries in the callee's dictionary.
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
      if (substitution.map Prod.fst = implementation.parameters ∧
          SourceSemantics.ParameterSubstitution.Exact substitution implementation.parameters ∧
          ProgramPredicate.applyParameters substitution implementation.head = goal) ∧
          implementation.wherePredicates.map (ProgramPredicate.applyParameters substitution) = premiseGoals then
        some substitution
      else none

theorem implementationSubstitution?_sound {implementation : ProgramImplementationSignature}
    {goal : ProgramPredicate} {premiseGoals : List ProgramPredicate}
    {substitution : TypeSystem.ParameterSubstitution}
    (found : implementationSubstitution? implementation goal premiseGoals =
      some substitution) :
    ImplementationHeadDetermines implementation goal substitution ∧
      implementation.wherePredicates.map (ProgramPredicate.applyParameters substitution) = premiseGoals := by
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

/-- The body in `FromIntegerMethodSelected`. Builtin Int contributes no trait
assumptions. The implementation and method contribute their own predicates. -/
def fromIntegerBodyInstance (p : SourceSemantics.Program) (impl : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) (definition : MethodDefinition)
    (subst : TypeSystem.ParameterSubstitution) : BodyInstance where
  context := declarationContext p.signatures definition.body.owner []
    ((impl.wherePredicates ++ method.wherePredicates).map (ProgramPredicate.applyParameters subst))
    (definition.body.solvedRequirements.map (StructuralSubstitution.applySolvedRequirement subst))
  source := StructuralSubstitution.applyTypedSource subst definition.body.source
  resultType := subst.apply definition.body.resultType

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
    (premises : List TraitEvidence)
    (entry : MethodEntry) : Option (BodyInstance × EvidenceEnvironment) :=
  match implementationSubstitution? entry.implementation goal (premises.map TraitEvidence.goal) with
  | none => none
  | some headSubstitution =>
      let substitution := methodInstantiation headSubstitution entry.method methodArguments
      let bodyInstance := methodBodyInstance program entry substitution
      match produceEnvironment? context callerEvidence methodRequirements
          ((dispatchPredicates entry.trait entry.implementation entry.method).map
            (ProgramPredicate.applyParameters substitution)) with
      | none => none
      | some methodEvidence =>
          match MethodDictionary.method? program.signatures.resolutionRules entry.definition.headerRecipe
              entry.trait entry.implementation entry.method substitution premises methodEvidence with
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
                    methodRequirements goal premises entry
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
      selectEntry? program context caller methodArguments methodRequirements goal premises entry := by
  simp only [selectMethod?, row, produced, indexed]

/-- Rewrite the remaining entry-local selection with the substitution, dictionary and tests
of that specialization. The instance may still be parameterized by the program. -/
theorem selectEntry?_of_facts {program context caller args requirements goal premises
    entry head methodEvidence calleeEvidence}
    (matched : implementationSubstitution? entry.implementation goal (premises.map TraitEvidence.goal) = some head)
    (produced : produceEnvironment? context caller requirements
       ((dispatchPredicates entry.trait entry.implementation entry.method).map
         (ProgramPredicate.applyParameters (methodInstantiation head entry.method args))) = some methodEvidence)
    (designated : MethodDictionary.method? program.signatures.resolutionRules entry.definition.headerRecipe
      entry.trait entry.implementation entry.method (methodInstantiation head entry.method args)
      premises methodEvidence = some calleeEvidence)
    (accepted : entryAccepted program goal entry (methodInstantiation head entry.method args) = true)
    (covered : evidenceCovers
      (methodBodyInstance program entry (methodInstantiation head entry.method args)).context
      calleeEvidence = true) :
    selectEntry? program context caller args requirements goal premises entry =
      some (methodBodyInstance program entry (methodInstantiation head entry.method args),
        calleeEvidence) := by
  simp only [selectEntry?, matched, produced, designated, accepted, covered, and_self, ite_true]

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
                          · next callee designated =>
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
                                    (implementationSubstitution?_sound headFound).1
                                    catalog.method_mem catalog.method_name methodOwner
                                    (produceEnvironment?_sound methodProduced)
                                    (.intro catalog.implementation_mem catalog.method_mem
                                      catalog.trait_mem methodOwner catalog.definition_mem
                                      catalog.definition_id owner exact
                                      (rangeWellFormed_sound range) rfl rfl rfl)
                                    ⟨(implementationSubstitution?_sound headFound).2, designated⟩
                                    (evidenceCovers_sound covers)⟩
                              · cases found
              · cases found
          · cases found

/-! ## The `fromInteger` of a builtin `Int` implementation -/

/-- What the selection of a literal's `fromInteger` reads in the catalog: the implementation,
its method `fromInteger` and the method's definition. The builtin `Int` has no trait signature. -/
structure IntegerEntry where
  implementation : ProgramImplementationSignature
  method : ProgramImplMethodSignature
  definition : MethodDefinition

/-- The entry of `fromInteger` in the implementation of an identity. -/
def integerEntry? (program : SourceSemantics.Program) (implementationId : Resolved.DeclarationId) :
    Option IntegerEntry :=
  match findImplementation? program implementationId with
  | some implementation =>
      match findMethod? implementation "fromInteger" with
      | some method =>
          match findMethodDefinition? program method.id with
          | some definition => some ⟨implementation, method, definition⟩
          | none => none
      | none => none
  | none => none

/-- What `integerEntry?` establishes of its result. -/
structure IntegerEntry.Found (program : SourceSemantics.Program)
    (implementationId : Resolved.DeclarationId) (entry : IntegerEntry) : Prop where
  implementation_mem : entry.implementation ∈ program.signatures.implementations
  implementation_id : entry.implementation.id = implementationId
  method_mem : entry.method ∈ entry.implementation.methods
  method_name : entry.method.name = "fromInteger"
  definition_mem : entry.definition ∈ program.methods
  definition_id : entry.definition.id = entry.method.id

theorem integerEntry?_sound {program : SourceSemantics.Program}
    {implementationId : Resolved.DeclarationId} {entry : IntegerEntry}
    (found : integerEntry? program implementationId = some entry) :
    entry.Found program implementationId := by
  unfold integerEntry? at found
  split at found
  · next implementation implementationFound =>
      split at found
      · next method methodFound =>
          split at found
          · next definition definitionFound =>
              cases found
              have sameImplementation := List.find?_some implementationFound
              have sameName := List.find?_some methodFound
              have sameMethod := List.find?_some definitionFound
              simp only [decide_eq_true_eq] at sameImplementation sameName sameMethod
              exact
                { implementation_mem := List.mem_of_find?_eq_some implementationFound
                  implementation_id := sameImplementation
                  method_mem := List.mem_of_find?_eq_some methodFound
                  method_name := sameName
                  definition_mem := List.mem_of_find?_eq_some definitionFound
                  definition_id := sameMethod }
          · cases found
      · cases found
  · cases found

/-- Whether an entry's parts belong together for a goal and the substitution is well formed. -/
def integerEntryAccepted (program : SourceSemantics.Program) (goal : ProgramPredicate)
    (entry : IntegerEntry) (substitution : TypeSystem.ParameterSubstitution) : Bool :=
  decide (goal.trait = entry.implementation.head.trait) &&
  decide (entry.definition.body.owner = entry.implementation.id) &&
  rangeWellFormed (Context.ofSignatures program.signatures) substitution

/-- The instance of an entry's `fromInteger` body and its dictionary, for a goal that the closed
evidence of a literal's requirement proves with these premises. -/
def selectIntegerEntry? (program : SourceSemantics.Program) (goal : ProgramPredicate)
    (premises : List TraitEvidence) (entry : IntegerEntry) :
    Option (BodyInstance × EvidenceEnvironment) :=
  match implementationSubstitution? entry.implementation goal (premises.map TraitEvidence.goal) with
  | none => none
  | some substitution =>
      let bodyInstance := fromIntegerBodyInstance program entry.implementation entry.method
        entry.definition substitution
      match MethodDictionary.integer? entry.method substitution premises with
      | none => none
      | some calleeEvidence =>
          if integerEntryAccepted program goal entry substitution = true ∧
              evidenceCovers bodyInstance.context calleeEvidence = true then
            some (bodyInstance, calleeEvidence)
          else none

/-- The instance of the `fromInteger` body that a literal's requirement selects at its type, and
the dictionary it runs under: the requirement's closed evidence names an implementation of the
builtin `Int`, as `FromIntegerMethodSelected` has it. -/
def selectFromInteger? (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (callerEvidence : EvidenceEnvironment) (requirement : RequirementId)
    (target : TypeSystem.Ty) : Option (BodyInstance × EvidenceEnvironment) :=
  match produceEvidence? context callerEvidence requirement
      (ProgramSignatures.builtinIntPredicate target) with
  | some (.implementation goal (.declaration implementationId) premises) =>
      match integerEntry? program implementationId with
      | some entry => selectIntegerEntry? program goal premises entry
      | none => none
  | _ => none

/-- Discharge the evidence and the catalog lookup once; the entry-local selection remains. -/
theorem selectFromInteger?_of_entry {program context caller requirement target goal
    implementationId premises entry}
    (produced : produceEvidence? context caller requirement
      (ProgramSignatures.builtinIntPredicate target) =
        some (.implementation goal (.declaration implementationId) premises))
    (indexed : integerEntry? program implementationId = some entry) :
    selectFromInteger? program context caller requirement target =
      selectIntegerEntry? program goal premises entry := by
  simp only [selectFromInteger?, produced, indexed]

/-- The entry-local selection from its substitution, dictionary and tests. -/
theorem selectIntegerEntry?_of_facts {program goal premises entry head calleeEvidence}
    (matched : implementationSubstitution? entry.implementation goal
      (premises.map TraitEvidence.goal) = some head)
    (designated : MethodDictionary.integer? entry.method head premises = some calleeEvidence)
    (accepted : integerEntryAccepted program goal entry head = true)
    (covered : evidenceCovers
      (fromIntegerBodyInstance program entry.implementation entry.method entry.definition
        head).context calleeEvidence = true) :
    selectIntegerEntry? program goal premises entry =
      some (fromIntegerBodyInstance program entry.implementation entry.method entry.definition
        head, calleeEvidence) := by
  simp only [selectIntegerEntry?, matched, designated, accepted, covered, and_self, ite_true]

theorem selectFromInteger?_sound {program : SourceSemantics.Program}
    {context : SourceSemantics.Context} {callerEvidence calleeEvidence : EvidenceEnvironment}
    {requirement : RequirementId} {target : TypeSystem.Ty} {bodyInstance : BodyInstance}
    (found : selectFromInteger? program context callerEvidence requirement target =
      some (bodyInstance, calleeEvidence)) :
    FromIntegerMethodSelected program context callerEvidence requirement target bodyInstance
      calleeEvidence := by
  unfold selectFromInteger? at found
  split at found
  · next goal implementationId premises produced =>
      split at found
      · next entry entryFound =>
          have produces := produceEvidence?_sound produced
          have goalEq : goal = ProgramSignatures.builtinIntPredicate target :=
            produces.evidence_goal_eq
          subst goalEq
          have catalog := integerEntry?_sound entryFound
          have sameImplementation := catalog.implementation_id
          subst sameImplementation
          unfold selectIntegerEntry? at found
          split at found
          · cases found
          · next substitution substitutionFound =>
              simp only at found
              split at found
              · cases found
              · next callee designated =>
                  split at found
                  · next accepted =>
                      cases found
                      obtain ⟨entryTests, covers⟩ := accepted
                      unfold integerEntryAccepted at entryTests
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at entryTests
                      obtain ⟨⟨headTrait, owner⟩, range⟩ := entryTests
                      exact .intro
                        (.intro produces
                          (.source catalog.implementation_mem headTrait catalog.method_mem
                            catalog.method_name catalog.definition_mem catalog.definition_id))
                        ⟨premises, rfl⟩ catalog.implementation_mem
                        (implementationSubstitution?_sound substitutionFound).1
                        catalog.method_mem catalog.method_name catalog.definition_mem
                        catalog.definition_id owner (rangeWellFormed_sound range) rfl rfl rfl
                        ⟨(implementationSubstitution?_sound substitutionFound).2, designated⟩
                        (evidenceCovers_sound covers)
                  · cases found
      · cases found
  · cases found

end Solcore.Prove.Eval
