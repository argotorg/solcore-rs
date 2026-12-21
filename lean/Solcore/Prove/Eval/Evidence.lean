import Solcore.SourceSemantics.Dynamic.Evidence

/-!
# Evidence, decided

The evaluator tests the premises about trait evidence where a rule asks for them. Main
declarations: `evidenceValid` (decides `EvidenceValid` by matching a rule's head against the
goal and testing what the match gives), `requirementProves`, `closeEvidence?`, and
`produceEnvironment?` (a reference's dictionary). Every function recurses structurally, so the
kernel evaluates a test of a closed program.

A rule whose `where` predicates name a variable or a parameter that its head does not name
gets the replacement from the goals of the evidence's premises (`matchPremises`): the first
premise whose predicate names the binder gives it.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The semantic tree of retained evidence -/

mutual

/-- The semantic tree that a retained implementation tree represents. -/
def traitEvidence : TypedTraitResolution.Evidence → TraitEvidence
  | .byImpl goal implId premises => .implementation goal implId (traitEvidences premises)
  | .byAssumption goal => .assumption goal
termination_by structural evidence => evidence

/-- `traitEvidence` on each tree of a list. -/
def traitEvidences : List TypedTraitResolution.Evidence → List TraitEvidence
  | [] => []
  | evidence :: rest => traitEvidence evidence :: traitEvidences rest
termination_by structural evidences => evidences

end

mutual

theorem traitEvidence_represents :
    ∀ retained : TypedTraitResolution.Evidence,
      ImplementationEvidenceRepresents retained (traitEvidence retained)
  | .byImpl _ _ premises => by
      rw [traitEvidence]
      exact .byImpl (traitEvidences_represent premises)
  | .byAssumption _ => by
      rw [traitEvidence]
      exact .byAssumption

theorem traitEvidences_represent :
    ∀ retained : List TypedTraitResolution.Evidence,
      Forall₂ ImplementationEvidenceRepresents retained (traitEvidences retained)
  | [] => by
      rw [traitEvidences]
      exact .nil
  | evidence :: rest => by
      rw [traitEvidences]
      exact .cons (traitEvidence_represents evidence) (traitEvidences_represent rest)

end

/-- The semantic tree that a requirement's retained evidence represents. -/
def predicateTraitEvidence : PredicateEvidence → TraitEvidence
  | .assumption goal => .assumption goal
  | .implementation retained => traitEvidence retained

theorem predicateTraitEvidence_represents (retained : PredicateEvidence) :
    PredicateEvidenceRepresents retained (predicateTraitEvidence retained) := by
  cases retained with
  | assumption goal => exact .assumption goal
  | implementation retained => exact .implementation (traitEvidence_represents retained)

/-! ## An implementation head's substitution -/

/-- Match a rule's type against a goal's, adding a replacement for each binder met for the
first time. The result is a proposal: `headSubstitution?` tests it. -/
def matchType : TypeSystem.Ty → TypeSystem.Ty → ImplSubstitution → Option ImplSubstitution
  | .variable metavariable, target, bound =>
      match bound.variables.lookup? metavariable with
      | some previous => if previous = target then some bound else none
      | none => some { bound with variables := bound.variables ++ [(metavariable, target)] }
  | .parameter parameter, target, bound =>
      match bound.parameters.lookup? parameter with
      | some previous => if previous = target then some bound else none
      | none => some { bound with parameters := bound.parameters ++ [(parameter, target)] }
  | .application function argument, .application targetFunction targetArgument, bound =>
      (matchType function targetFunction bound).bind (matchType argument targetArgument)
  | .function parameter result, .function targetParameter targetResult, bound =>
      (matchType parameter targetParameter bound).bind (matchType result targetResult)
  | .product left right, .product targetLeft targetRight, bound =>
      (matchType left targetLeft bound).bind (matchType right targetRight)
  | .mapping key value, .mapping targetKey targetValue, bound =>
      (matchType key targetKey bound).bind (matchType value targetValue)
  | .proxy inner, .proxy target, bound => matchType inner target bound
  | .comptime inner, .comptime target, bound => matchType inner target bound
  | pattern, target, bound => if pattern = target then some bound else none

/-- `matchType` on two lists of types, position by position. -/
def matchTypes :
    List TypeSystem.Ty → List TypeSystem.Ty → ImplSubstitution → Option ImplSubstitution
  | [], [], bound => some bound
  | pattern :: patterns, target :: targets, bound =>
      (matchType pattern target bound).bind (matchTypes patterns targets)
  | _, _, _ => none

instance (substitution : ImplSubstitution) (rule : ProgramImplRule) :
    Decidable (substitution.ExactFor rule) :=
  decidable_of_iff
    (((implRuleParameters rule).Nodup ∧
        (SourceSemantics.ParameterSubstitution.domain substitution.parameters).Perm
          (implRuleParameters rule)) ∧
      (implRuleVariables rule).Nodup ∧
        substitution.variables.domain.Perm (implRuleVariables rule))
    ⟨fun ⟨⟨parametersNodup, parametersPerm⟩, variablesNodup, variablesPerm⟩ =>
        ⟨⟨parametersNodup, parametersPerm⟩, ⟨variablesNodup, variablesPerm⟩⟩,
      fun exact =>
        ⟨⟨exact.parameters.parameters_nodup, exact.parameters.domain_permutation⟩,
          exact.variables.variables_nodup, exact.variables.domain_permutation⟩⟩

/-- `matchType` on the subject and the arguments of a rule's predicate against a goal's. -/
def matchPredicate (pattern goal : ProgramPredicate) (bound : ImplSubstitution) :
    Option ImplSubstitution :=
  (matchType pattern.subject goal.subject bound).bind
    (matchTypes pattern.arguments goal.arguments)

/-- The binders that a rule's head does not name: each `where` predicate is matched against
the goal of the premise at its position, which adds a replacement for each binder met for
the first time. A predicate that does not match adds none. The result is a proposal. -/
def matchPremises :
    List ProgramPredicate → List ProgramPredicate → ImplSubstitution → ImplSubstitution
  | pattern :: patterns, goal :: goals, bound =>
      matchPremises patterns goals ((matchPredicate pattern goal bound).getD bound)
  | _, _, bound => bound

/-- The substitution at which a rule's head is the goal: the one that matching the head, and
then the `where` predicates against the goals of the premises, proposes, when it covers the
rule's binders exactly and gives the goal. -/
def headSubstitution? (rule : ProgramImplRule) (goal : ProgramPredicate)
    (premiseGoals : List ProgramPredicate) : Option ImplSubstitution :=
  match matchPredicate rule.head goal ⟨[], []⟩ with
  | none => none
  | some bound =>
      if (matchPremises rule.wherePredicates premiseGoals bound).ExactFor rule ∧
          (matchPremises rule.wherePredicates premiseGoals bound).applyPredicate rule.head =
            goal then
        some (matchPremises rule.wherePredicates premiseGoals bound)
      else none

theorem headSubstitution?_sound {rule : ProgramImplRule} {goal : ProgramPredicate}
    {premiseGoals : List ProgramPredicate} {substitution : ImplSubstitution}
    (found : headSubstitution? rule goal premiseGoals = some substitution) :
    ImplHeadInstantiates rule goal
      (rule.wherePredicates.map substitution.applyPredicate) := by
  unfold headSubstitution? at found
  split at found
  · cases found
  · split at found
    · next accepted =>
        cases found
        exact .intro _ accepted.1 accepted.2 rfl
    · cases found

/-! ## Validity of a semantic tree -/

mutual

/-- Whether a semantic tree proves the goal from the assumptions and the rules. An
implementation node is tested against the first rule that has its identity. -/
def evidenceValid (assumptions : List ProgramPredicate) (rules : List ProgramImplRule)
    (goal : ProgramPredicate) : TraitEvidence → Bool
  | .assumption stated =>
      decide (stated = goal) && assumptions.any (fun assumption => decide (assumption = goal))
  | .implementation stated implId premises =>
      decide (stated = goal) &&
        match rules.find? (fun rule => rule.id = implId) with
        | none => false
        | some rule =>
            match headSubstitution? rule goal (premises.map TraitEvidence.goal) with
            | none => false
            | some substitution =>
                evidencesValid assumptions rules
                  (rule.wherePredicates.map substitution.applyPredicate) premises
termination_by structural evidence => evidence

/-- `evidenceValid` of each tree at the goal of its position. -/
def evidencesValid (assumptions : List ProgramPredicate) (rules : List ProgramImplRule)
    (goals : List ProgramPredicate) : List TraitEvidence → Bool
  | [] => goals.isEmpty
  | evidence :: rest =>
      match goals with
      | [] => false
      | goal :: remaining =>
          evidenceValid assumptions rules goal evidence &&
            evidencesValid assumptions rules remaining rest
termination_by structural evidences => evidences

end

mutual

theorem evidenceValid_sound {assumptions : List ProgramPredicate}
    {rules : List ProgramImplRule} :
    ∀ {goal : ProgramPredicate} (evidence : TraitEvidence),
      evidenceValid assumptions rules goal evidence = true →
        EvidenceValid assumptions rules goal evidence
  | goal, .assumption stated, accepted => by
      rw [evidenceValid] at accepted
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at accepted
      obtain ⟨rfl, assumption, member, rfl⟩ := accepted
      exact .assumption member
  | goal, .implementation stated implId premises, accepted => by
      rw [evidenceValid] at accepted
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨rfl, accepted⟩ := accepted
      split at accepted
      · cases accepted
      · next rule found =>
          split at accepted
          · cases accepted
          · next substitution head =>
              have identity : rule.id = implId := by
                simpa using List.find?_some found
              exact .implementation (List.mem_of_find?_eq_some found) identity
                (headSubstitution?_sound head)
                (evidencesValid_sound premises accepted)

theorem evidencesValid_sound {assumptions : List ProgramPredicate}
    {rules : List ProgramImplRule} :
    ∀ {goals : List ProgramPredicate} (evidences : List TraitEvidence),
      evidencesValid assumptions rules goals evidences = true →
        Forall₂ (EvidenceValid assumptions rules) goals evidences
  | goals, [], accepted => by
      rw [evidencesValid] at accepted
      cases goals with
      | nil => exact .nil
      | cons _ _ => cases accepted
  | goals, evidence :: rest, accepted => by
      cases goals with
      | nil =>
          rw [evidencesValid] at accepted
          cases accepted
      | cons goal remaining =>
          rw [evidencesValid] at accepted
          simp only [Bool.and_eq_true] at accepted
          exact .cons (evidenceValid_sound evidence accepted.1)
            (evidencesValid_sound rest accepted.2)

end

/-! ## Requirements -/

/-- The first solved requirement of the context with this identity. -/
def findRequirement? (context : SourceSemantics.Context) (id : RequirementId) :
    Option SolvedRequirement :=
  context.solvedRequirements.find? (fun requirement => requirement.id = id)

theorem findRequirement?_sound {context : SourceSemantics.Context} {id : RequirementId}
    {requirement : SolvedRequirement}
    (found : findRequirement? context id = some requirement) :
    ContainsRequirement context id requirement := by
  unfold findRequirement? at found
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- Whether a solved requirement's retained evidence is valid in its context. -/
def requirementValid (context : SourceSemantics.Context) (requirement : SolvedRequirement) : Bool :=
  evidenceValid context.assumptions context.signatures.resolutionRules requirement.predicate
    (predicateTraitEvidence requirement.evidence)

theorem requirementValid_sound {context : SourceSemantics.Context} {requirement : SolvedRequirement}
    (accepted : requirementValid context requirement = true) :
    SolvedRequirementValid context requirement :=
  .intro (.intro (predicateTraitEvidence_represents requirement.evidence)
    (evidenceValid_sound _ accepted))

/-- Whether the requirement of this identity proves the predicate. -/
def requirementProves (context : SourceSemantics.Context) (id : RequirementId)
    (predicate : ProgramPredicate) : Bool :=
  match findRequirement? context id with
  | none => false
  | some requirement =>
      decide (requirement.predicate = predicate) && requirementValid context requirement

theorem requirementProves_sound {context : SourceSemantics.Context} {id : RequirementId}
    {predicate : ProgramPredicate}
    (accepted : requirementProves context id predicate = true) :
    RequirementProves context id predicate := by
  unfold requirementProves at accepted
  split at accepted
  · cases accepted
  · next requirement found =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact ⟨requirement, findRequirement?_sound found, accepted.1,
        requirementValid_sound accepted.2⟩

/-! ## Closing evidence with a dictionary -/

mutual
  /-- Whether two evidence trees are the same tree. -/
  def evidenceSame : TraitEvidence → TraitEvidence → Bool
    | .assumption first, .assumption second => decide (first = second)
    | .implementation first firstId firstPremises, .implementation second secondId secondPremises =>
        decide (first = second) && decide (firstId = secondId) &&
          premisesSame firstPremises secondPremises
    | _, _ => false

  /-- Whether two lists of evidence trees are the same, tree by tree. -/
  def premisesSame : List TraitEvidence → List TraitEvidence → Bool
    | [], [] => true
    | first :: firstRest, second :: secondRest =>
        evidenceSame first second && premisesSame firstRest secondRest
    | _, _ => false
end

/-- The first entry of a dictionary for this goal, when every later entry for the same goal holds
the same evidence. A dictionary that holds one goal with two evidences has no answer here, though
the relation's lookup takes the first. Two givens of a callee become one goal when the SAIL reader
treats two function types the Rust compiler distinguishes as one (an argument list and a tuple of
the same types). The Rust compiler passes each given by position, so the first entry need not be
the evidence the compiled code uses. -/
def lookupEvidence? : EvidenceEnvironment → ProgramPredicate → Option TraitEvidence
  | [], _ => none
  | (candidate, evidence) :: rest, goal =>
      if candidate = goal then
        if rest.all (fun entry => !decide (entry.1 = goal) || evidenceSame entry.2 evidence) then
          some evidence
        else none
      else lookupEvidence? rest goal

theorem lookupEvidence?_sound :
    ∀ {environment : EvidenceEnvironment} {goal : ProgramPredicate} {evidence : TraitEvidence},
      lookupEvidence? environment goal = some evidence → environment.LooksUp goal evidence
  | [], _, _, found => by cases found
  | (candidate, entry) :: rest, goal, evidence, found => by
      rw [lookupEvidence?] at found
      split at found
      · next same =>
          split at found
          · cases found
            cases same
            exact .head
          · cases found
      · next different => exact .tail different (lookupEvidence?_sound found)

mutual

/-- Replace every assumption leaf by the dictionary's entry for its goal. -/
def closeEvidence? (environment : EvidenceEnvironment) : TraitEvidence → Option TraitEvidence
  | .assumption goal => lookupEvidence? environment goal
  | .implementation goal implId premises =>
      match closeEvidences? environment premises with
      | none => none
      | some closed => some (.implementation goal implId closed)
termination_by structural evidence => evidence

/-- `closeEvidence?` on each tree of a list. -/
def closeEvidences? (environment : EvidenceEnvironment) :
    List TraitEvidence → Option (List TraitEvidence)
  | [] => some []
  | evidence :: rest =>
      match closeEvidence? environment evidence with
      | none => none
      | some closed =>
          match closeEvidences? environment rest with
          | none => none
          | some closedRest => some (closed :: closedRest)
termination_by structural evidences => evidences

end

mutual

theorem closeEvidence?_sound {environment : EvidenceEnvironment} :
    ∀ (opened : TraitEvidence) {closed : TraitEvidence},
      closeEvidence? environment opened = some closed →
        EvidenceCloses environment opened closed
  | .assumption goal, closed, found => by
      rw [closeEvidence?] at found
      exact .assumption (lookupEvidence?_sound found)
  | .implementation goal implId premises, closed, found => by
      rw [closeEvidence?] at found
      split at found
      · cases found
      · next closedPremises premisesClosed =>
          cases found
          exact .implementation (closeEvidences?_sound premises premisesClosed)

theorem closeEvidences?_sound {environment : EvidenceEnvironment} :
    ∀ (opened : List TraitEvidence) {closed : List TraitEvidence},
      closeEvidences? environment opened = some closed →
        Forall₂ (EvidenceCloses environment) opened closed
  | [], closed, found => by
      rw [closeEvidences?] at found
      cases found
      exact .nil
  | evidence :: rest, closed, found => by
      rw [closeEvidences?] at found
      split at found
      · cases found
      · next closedHead headClosed =>
          split at found
          · cases found
          · next closedRest restClosed =>
              cases found
              exact .cons (closeEvidence?_sound evidence headClosed)
                (closeEvidences?_sound rest restClosed)

end

/-- The closed evidence of one requirement at a predicate: the requirement's own evidence,
valid in its context, closed with the caller's dictionary, and valid without assumptions. -/
def produceEvidence? (context : SourceSemantics.Context) (environment : EvidenceEnvironment)
    (id : RequirementId) (predicate : ProgramPredicate) : Option TraitEvidence :=
  match findRequirement? context id with
  | none => none
  | some requirement =>
      if requirement.predicate = predicate ∧ requirementValid context requirement = true then
        match closeEvidence? environment (predicateTraitEvidence requirement.evidence) with
        | none => none
        | some closed =>
            if evidenceValid [] context.signatures.resolutionRules predicate closed = true then
              some closed
            else none
      else none

theorem produceEvidence?_sound {context : SourceSemantics.Context}
    {environment : EvidenceEnvironment} {id : RequirementId} {predicate : ProgramPredicate}
    {closed : TraitEvidence}
    (produced : produceEvidence? context environment id predicate = some closed) :
    RequirementProducesEvidence context environment id predicate closed := by
  unfold produceEvidence? at produced
  split at produced
  · cases produced
  · next requirement found =>
      split at produced
      · next accepted =>
          split at produced
          · cases produced
          · next candidate closes =>
              split at produced
              · next valid =>
                  cases produced
                  exact .intro (findRequirement?_sound found) accepted.1
                    (predicateTraitEvidence_represents requirement.evidence)
                    (requirementValid_sound accepted.2) (closeEvidence?_sound _ closes)
                    (evidenceValid_sound _ valid)
              · cases produced
      · cases produced

/-- The dictionary of a reference: the closed evidence of each owned requirement at the
predicate of its position. -/
def produceEnvironment? (context : SourceSemantics.Context) (environment : EvidenceEnvironment) :
    List RequirementId → List ProgramPredicate → Option EvidenceEnvironment
  | [], predicates => if predicates.isEmpty then some [] else none
  | id :: ids, predicates =>
      match predicates with
      | [] => none
      | predicate :: rest =>
          match produceEvidence? context environment id predicate with
          | none => none
          | some evidence =>
              match produceEnvironment? context environment ids rest with
              | none => none
              | some produced => some ((predicate, evidence) :: produced)

theorem produceEnvironment?_sound {context : SourceSemantics.Context}
    {environment : EvidenceEnvironment} :
    ∀ {ids : List RequirementId} {predicates : List ProgramPredicate}
      {produced : EvidenceEnvironment},
      produceEnvironment? context environment ids predicates = some produced →
        RequirementsProduceEnvironment context environment ids predicates produced
  | [], predicates, _, found => by
      rw [produceEnvironment?] at found
      cases predicates with
      | nil =>
          cases found
          exact .nil
      | cons _ _ => cases found
  | id :: ids, predicates, _, found => by
      cases predicates with
      | nil =>
          rw [produceEnvironment?] at found
          cases found
      | cons predicate rest =>
          rw [produceEnvironment?] at found
          split at found
          · cases found
          · next evidence head =>
              split at found
              · cases found
              · next produced tail =>
                  cases found
                  exact .cons (produceEvidence?_sound head) (produceEnvironment?_sound tail)

/-! ## Dictionaries -/

theorem looksUp_mem {environment : EvidenceEnvironment} {goal : ProgramPredicate}
    {evidence : TraitEvidence} (found : environment.LooksUp goal evidence) :
    (goal, evidence) ∈ environment := by
  induction found with
  | head => exact List.mem_cons_self
  | tail _ _ induction => exact List.mem_cons_of_mem _ induction

/-- Whether a dictionary can be the dictionary of a body in this context: each of its entries
is valid without assumptions, and it has an entry for every assumption of the context. -/
def evidenceCovers (context : SourceSemantics.Context) (environment : EvidenceEnvironment) :
    Bool :=
  environment.all (fun entry =>
      evidenceValid [] context.signatures.resolutionRules entry.1 entry.2) &&
    context.assumptions.all (fun predicate => (lookupEvidence? environment predicate).isSome)

theorem evidenceCovers_sound {context : SourceSemantics.Context}
    {environment : EvidenceEnvironment}
    (accepted : evidenceCovers context environment = true) : environment.Covers context := by
  unfold evidenceCovers at accepted
  simp only [Bool.and_eq_true, List.all_eq_true] at accepted
  obtain ⟨valid, supplied⟩ := accepted
  refine ⟨?_, ?_⟩
  · intro goal evidence found
    exact evidenceValid_sound evidence (valid _ (looksUp_mem found))
  · intro predicate member
    obtain ⟨evidence, found⟩ := Option.isSome_iff_exists.mp (supplied predicate member)
    exact ⟨evidence, lookupEvidence?_sound found⟩

end Solcore.Prove.Eval
