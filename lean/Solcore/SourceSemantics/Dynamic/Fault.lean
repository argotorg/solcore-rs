import Solcore.SourceSemantics.Dynamic.Evaluation
import Solcore.SourceSemantics.Dynamic.GeneralizedClosure

/-!
# Faults

The positive evidence of failure, which is not a total complement of success. Main declarations:
`Dynamic.ExpressionFaults`, `Dynamic.StatementFaults`, `Dynamic.BodyFaults`,
`Dynamic.CallableFaults`, `Dynamic.ExpressionEvaluatesOutcome`.
-/

/-!
Declarative faulting big-step dynamics for resolved source programs.

This module deliberately complements, rather than changes, `Evaluation`.  A
fault is justified by positive structural evidence (an absent occurrence, an
unbound identifier, a missing heap cell, a value-shape mismatch, an
unavailable requirement, or a fault in the selected child).  In particular,
there is no rule which turns failure to construct a successful evaluation into
an arbitrary `SemanticFault`.

Successful prefixes use the existing fuel-free relations.  Consequently each
propagation derivation records exactly the effects performed before its chosen
faulting child.  The relation does not assert uniqueness, totality, or a global
first-fault policy for forged malformed carriers; those properties require the
static whole-program invariants.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open Frontend
open Frontend.SourceInference
open TypeSystem

/-! ## Structural absence and shape evidence -/

/-- An expression identity is absent from a heterogeneous occurrence table. -/
inductive ExpressionAbsentIn : List Node → ExpressionId → Prop where
  | nil (id : ExpressionId) : ExpressionAbsentIn [] id
  | expression
      {node : ExpressionNode} {nodes : List Node} {id : ExpressionId}
      (different : node.id ≠ id)
      (tail : ExpressionAbsentIn nodes id) :
      ExpressionAbsentIn (.expression node :: nodes) id
  | statement
      {node : StatementNode} {nodes : List Node} {id : ExpressionId}
      (tail : ExpressionAbsentIn nodes id) :
      ExpressionAbsentIn (.statement node :: nodes) id

/-- A statement identity is absent from a heterogeneous occurrence table. -/
inductive StatementAbsentIn : List Node → StatementId → Prop where
  | nil (id : StatementId) : StatementAbsentIn [] id
  | expression
      {node : ExpressionNode} {nodes : List Node} {id : StatementId}
      (tail : StatementAbsentIn nodes id) :
      StatementAbsentIn (.expression node :: nodes) id
  | statement
      {node : StatementNode} {nodes : List Node} {id : StatementId}
      (different : node.id ≠ id)
      (tail : StatementAbsentIn nodes id) :
      StatementAbsentIn (.statement node :: nodes) id

def ExpressionMissing (source : TypedSource) (id : ExpressionId) : Prop :=
  ExpressionAbsentIn source.nodes id

def StatementMissing (source : TypedSource) (id : StatementId) : Prop :=
  StatementAbsentIn source.nodes id

namespace ExpressionAbsentIn

theorem excludes_mem
    {nodes : List Node} {id : ExpressionId}
    (absent : ExpressionAbsentIn nodes id) {node : ExpressionNode} :
    Node.expression node ∉ nodes ∨ node.id ≠ id := by
  induction absent with
  | nil => simp
  | @expression head nodes id different tail induction =>
      by_cases same : node = head
      · subst node
        exact .inr different
      · rcases induction with missing | differentId
        · exact .inl (by simpa [same] using missing)
        · exact .inr differentId
  | @statement head nodes id tail induction =>
      rcases induction with missing | differentId
      · exact .inl (by simpa using missing)
      · exact .inr differentId

theorem excludes_contains
    {source : TypedSource} {id : ExpressionId}
    (absent : ExpressionMissing source id) {node : ExpressionNode} :
    ¬ ContainsExpression source id node := by
  intro contains
  rcases contains with ⟨member, rfl⟩
  rcases absent.excludes_mem (node := node) with missing | different
  · exact missing member
  · exact different rfl

end ExpressionAbsentIn

namespace StatementAbsentIn

theorem excludes_mem
    {nodes : List Node} {id : StatementId}
    (absent : StatementAbsentIn nodes id) {node : StatementNode} :
    Node.statement node ∉ nodes ∨ node.id ≠ id := by
  induction absent with
  | nil => simp
  | @expression head nodes id tail induction =>
      rcases induction with missing | differentId
      · exact .inl (by simpa using missing)
      · exact .inr differentId
  | @statement head nodes id different tail induction =>
      by_cases same : node = head
      · subst node
        exact .inr different
      · rcases induction with missing | differentId
        · exact .inl (by simpa [same] using missing)
        · exact .inr differentId

theorem excludes_contains
    {source : TypedSource} {id : StatementId}
    (absent : StatementMissing source id) {node : StatementNode} :
    ¬ ContainsStatement source id node := by
  intro contains
  rcases contains with ⟨member, rfl⟩
  rcases absent.excludes_mem (node := node) with missing | different
  · exact missing member
  · exact different rfl

end StatementAbsentIn

/-- First-match lexical lookup has reached the end without finding `id`. -/
inductive Environment.Unbound : Environment → Resolved.LocalId → Prop where
  | nil (id : Resolved.LocalId) : Environment.Unbound [] id
  | cons
      {environment : Environment} {id other : Resolved.LocalId}
      {location : Location}
      (different : other ≠ id)
      (tail : Environment.Unbound environment id) :
      Environment.Unbound ((other, location) :: environment) id

namespace Environment.Unbound

theorem excludes_lookup
    {environment : Environment} {id : Resolved.LocalId}
    (unbound : Environment.Unbound environment id) {location : Location} :
    ¬ Environment.LooksUp environment id location := by
  intro lookup
  induction unbound with
  | nil => cases lookup
  | cons different _ induction =>
      cases lookup with
      | head => exact different rfl
      | tail _ rest => exact induction rest

end Environment.Unbound

/-- A natural index lies strictly beyond the cells present in a heap list. -/
inductive CellMissingAt : List Cell → Nat → Prop where
  | nil (index : Nat) : CellMissingAt [] index
  | tail {cell : Cell} {cells : List Cell} {index : Nat}
      (rest : CellMissingAt cells index) :
      CellMissingAt (cell :: cells) (index + 1)

def Heap.Dangling (heap : Heap) (location : Location) : Prop :=
  CellMissingAt heap.cells location.index

namespace CellMissingAt

theorem excludes_cellAt
    {cells : List Cell} {index : Nat}
    (missing : CellMissingAt cells index) {cell : Cell} :
    ¬ Heap.CellAt cells index cell := by
  intro selected
  induction missing with
  | nil => cases selected
  | tail _ induction =>
      cases selected with
      | tail rest => exact induction rest

end CellMissingAt

namespace Heap.Dangling

theorem excludes_read
    {heap : Heap} {location : Location}
    (dangling : Heap.Dangling heap location) {cell : Cell} :
    ¬ Heap.Reads heap location cell := by
  intro read
  cases read with
  | intro selected => exact dangling.excludes_cellAt selected

end Heap.Dangling

/-- First-match runtime evidence lookup reaches the end without the goal. -/
inductive EvidenceEnvironment.Unbound :
    EvidenceEnvironment → ProgramPredicate → Prop where
  | nil (goal : ProgramPredicate) : EvidenceEnvironment.Unbound [] goal
  | cons
      {environment : EvidenceEnvironment}
      {goal other : ProgramPredicate} {evidence : TraitEvidence}
      (different : other ≠ goal)
      (tail : EvidenceEnvironment.Unbound environment goal) :
      EvidenceEnvironment.Unbound ((other, evidence) :: environment) goal

namespace EvidenceEnvironment.Unbound

theorem excludes_lookup
    {environment : EvidenceEnvironment} {goal : ProgramPredicate}
    (unbound : EvidenceEnvironment.Unbound environment goal)
    {evidence : TraitEvidence} :
    ¬ environment.LooksUp goal evidence := by
  intro lookup
  induction unbound with
  | nil => cases lookup
  | cons different _ induction =>
      cases lookup with
      | head => exact different rfl
      | tail _ rest => exact induction rest

end EvidenceEnvironment.Unbound

namespace EvidenceEnvironment

/-- First-match lookup either selects concrete evidence or constructively
reaches the end of the dictionary without finding the requested goal. -/
theorem lookup_or_unbound
    (environment : EvidenceEnvironment) (goal : ProgramPredicate) :
    (∃ evidence, environment.LooksUp goal evidence) ∨
      environment.Unbound goal := by
  induction environment with
  | nil => exact .inr (.nil goal)
  | cons entry rest induction =>
      rcases entry with ⟨other, evidence⟩
      by_cases same : other = goal
      · subst other
        exact .inl ⟨evidence, .head⟩
      · rcases induction with ⟨foundEvidence, found⟩ | unbound
        · exact .inl ⟨foundEvidence, .tail same found⟩
        · exact .inr (.cons same unbound)

end EvidenceEnvironment

/- Closing a retained evidence tree faults at its first missing assumption. -/
mutual
  inductive EvidenceClosureFaults (environment : EvidenceEnvironment) :
      TraitEvidence → Prop where
    | assumption
        {goal : ProgramPredicate}
        (missing : environment.Unbound goal) :
        EvidenceClosureFaults environment (.assumption goal)
    | implementation
        {goal : ProgramPredicate} {implementation : ProgramImplId}
        {premises : List TraitEvidence}
        (premise : EvidenceClosuresFault environment premises) :
        EvidenceClosureFaults environment
          (.implementation goal implementation premises)

  inductive EvidenceClosuresFault (environment : EvidenceEnvironment) :
      List TraitEvidence → Prop where
    | head
        {evidence : TraitEvidence} {rest : List TraitEvidence}
        (fault : EvidenceClosureFaults environment evidence) :
        EvidenceClosuresFault environment (evidence :: rest)
    | tail
        {evidence closed : TraitEvidence} {rest : List TraitEvidence}
        (head : EvidenceCloses environment evidence closed)
        (fault : EvidenceClosuresFault environment rest) :
        EvidenceClosuresFault environment (evidence :: rest)
end

mutual
  /-- Closing one retained evidence tree either produces a closed tree or
  identifies a missing assumption at a finite position in that tree. -/
  theorem EvidenceCloses.exists_or_fault
      (environment : EvidenceEnvironment) (openEvidence : TraitEvidence) :
      (∃ closedEvidence,
        EvidenceCloses environment openEvidence closedEvidence) ∨
        EvidenceClosureFaults environment openEvidence := by
    cases openEvidence with
    | assumption goal =>
        rcases environment.lookup_or_unbound goal with
          ⟨evidence, found⟩ | unbound
        · exact .inl ⟨evidence, .assumption found⟩
        · exact .inr (.assumption unbound)
    | implementation goal implementation premises =>
        rcases Forall₂EvidenceCloses.exists_or_fault environment premises with
          ⟨closedPremises, closes⟩ | fault
        · exact .inl ⟨.implementation goal implementation closedPremises,
            .implementation closes⟩
        · exact .inr (.implementation fault)

  /-- Closing a retained evidence spine either closes every entry in order or
  identifies the first entry whose evidence tree faults. -/
  theorem Forall₂EvidenceCloses.exists_or_fault
      (environment : EvidenceEnvironment) (openEvidence : List TraitEvidence) :
      (∃ closedEvidence,
        Forall₂ (EvidenceCloses environment) openEvidence closedEvidence) ∨
        EvidenceClosuresFault environment openEvidence := by
    cases openEvidence with
    | nil => exact .inl ⟨[], .nil⟩
    | cons evidence rest =>
        rcases EvidenceCloses.exists_or_fault environment evidence with
          ⟨closedEvidence, closes⟩ | fault
        · rcases Forall₂EvidenceCloses.exists_or_fault environment rest with
            ⟨closedRest, restCloses⟩ | restFault
          · exact .inl ⟨closedEvidence :: closedRest,
              .cons closes restCloses⟩
          · exact .inr (.tail closes restFault)
        · exact .inr (.head fault)
end

mutual
  /-- A retained evidence tree cannot both close successfully and fault while
  closing against the same runtime environment. -/
  theorem EvidenceCloses.excludes_fault
      {environment : EvidenceEnvironment}
      {openEvidence closedEvidence : TraitEvidence}
      (closes : EvidenceCloses environment openEvidence closedEvidence)
      (fault : EvidenceClosureFaults environment openEvidence) : False := by
    cases closes with
    | assumption found =>
        cases fault with
        | assumption missing => exact missing.excludes_lookup found
    | implementation premises =>
        cases fault with
        | implementation premise =>
            exact premise.excludes_closure premises

  /-- A list of retained evidence trees cannot both close pointwise and fault
  at one of its entries against the same runtime environment. -/
  theorem EvidenceClosuresFault.excludes_closure
      {environment : EvidenceEnvironment}
      {openEvidence closedEvidence : List TraitEvidence}
      (fault : EvidenceClosuresFault environment openEvidence)
      (closes : Forall₂ (EvidenceCloses environment)
        openEvidence closedEvidence) : False := by
    cases fault with
    | head evidenceFault =>
        cases closes with
        | cons evidenceCloses _ =>
            exact evidenceCloses.excludes_fault evidenceFault
    | tail _ restFault =>
        cases closes with
        | cons _ restCloses =>
            exact restFault.excludes_closure restCloses
end

/-- A stable requirement identity is absent from the current ledger. -/
def RequirementMissing (context : Context) (id : RequirementId) : Prop :=
  ∀ requirement, requirement ∈ context.solvedRequirements → requirement.id ≠ id

/-- Every stable requirement identity either selects a retained ledger row or
is constructively absent from the ledger. -/
theorem requirement_contains_or_missing
    (context : Context) (id : RequirementId) :
    (∃ requirement, ContainsRequirement context id requirement) ∨
      RequirementMissing context id := by
  classical
  by_cases contains : ∃ requirement,
      ContainsRequirement context id requirement
  · exact .inl contains
  · right
    intro requirement member equal
    exact contains ⟨requirement, member, equal⟩

/-- A requirement has a concrete structural reason it cannot close. -/
inductive RequirementUnavailable (context : Context)
    (environment : EvidenceEnvironment) : RequirementId → Prop where
  | missing
      {id : RequirementId}
      (absent : RequirementMissing context id) :
      RequirementUnavailable context environment id
  | evidence
      {id : RequirementId} {requirement : SolvedRequirement}
      {openEvidence : TraitEvidence}
      (contains : ContainsRequirement context id requirement)
      (representation : PredicateEvidenceRepresents requirement.evidence
        openEvidence)
      (fault : EvidenceClosureFaults environment openEvidence) :
      RequirementUnavailable context environment id

/-- Locate the first unavailable identity after structurally closing a prefix. -/
inductive RequirementListFaults (context : Context)
    (environment : EvidenceEnvironment) : List RequirementId → RequirementId → Prop where
  | head
      {id : RequirementId} {ids : List RequirementId}
      (fault : RequirementUnavailable context environment id) :
      RequirementListFaults context environment (id :: ids) id
  | tail
      {id failed : RequirementId} {ids : List RequirementId}
      {predicate : ProgramPredicate} {closed : TraitEvidence}
      (head : RequirementProducesEvidence context environment id predicate closed)
      (fault : RequirementListFaults context environment ids failed) :
      RequirementListFaults context environment (id :: ids) failed

/-- Close paired requirement/predicate sequences until the first fault. -/
inductive RequirementsFault (context : Context)
    (environment : EvidenceEnvironment) :
    List RequirementId → List ProgramPredicate → RequirementId → Prop where
  | head
      {id : RequirementId} {ids : List RequirementId}
      {predicate : ProgramPredicate} {predicates : List ProgramPredicate}
      (fault : RequirementUnavailable context environment id) :
      RequirementsFault context environment (id :: ids)
        (predicate :: predicates) id
  | tail
      {id failed : RequirementId} {ids : List RequirementId}
      {predicate : ProgramPredicate} {predicates : List ProgramPredicate}
      {closed : TraitEvidence}
      (head : RequirementProducesEvidence context environment id predicate closed)
      (fault : RequirementsFault context environment ids predicates failed) :
      RequirementsFault context environment (id :: ids)
        (predicate :: predicates) failed

namespace RequirementProducesEvidence

/-- An identity-unique requirement ledger cannot both close one retained
requirement and report that same identity unavailable. -/
theorem excludes_unavailable
    {context : Context} {environment : EvidenceEnvironment}
    {id : RequirementId} {predicate : ProgramPredicate}
    {closedEvidence : TraitEvidence}
    (unique : RequirementIdsUnique context)
    (produces : RequirementProducesEvidence context environment id predicate
      closedEvidence)
    (unavailable : RequirementUnavailable context environment id) : False := by
  cases produces with
  | intro contains _ representation _ closes _ =>
      cases unavailable with
      | missing absent =>
          exact absent _ contains.1 contains.2
      | evidence otherContains otherRepresentation fault =>
          have requirement_eq := unique.contains_unique contains otherContains
          subst requirement_eq
          have evidence_eq := representation.functional otherRepresentation
          subst evidence_eq
          exact closes.excludes_fault fault

end RequirementProducesEvidence

namespace RequirementsProduceEnvironment

/-- Successful closure of a paired requirement spine excludes every
first-fault derivation for the same identities and predicates. -/
theorem excludes_fault
    {context : Context} {callerEnvironment producedEnvironment :
      EvidenceEnvironment}
    {requirements : List RequirementId}
    {predicates : List ProgramPredicate} {failed : RequirementId}
    (unique : RequirementIdsUnique context)
    (produces : RequirementsProduceEnvironment context callerEnvironment
      requirements predicates producedEnvironment)
    (fault : RequirementsFault context callerEnvironment requirements
      predicates failed) : False := by
  induction produces generalizing failed with
  | nil => cases fault
  | cons head _ induction =>
      cases fault with
      | head unavailable => exact head.excludes_unavailable unique unavailable
      | tail _ tailFault => exact induction tailFault

/-- Forgetting the predicate output does not weaken exclusion: a successfully
closed requirement spine also excludes the predicate-independent list fault
judgment for the same identity sequence. -/
theorem excludes_list_fault
    {context : Context} {callerEnvironment producedEnvironment :
      EvidenceEnvironment}
    {requirements : List RequirementId}
    {predicates : List ProgramPredicate} {failed : RequirementId}
    (unique : RequirementIdsUnique context)
    (produces : RequirementsProduceEnvironment context callerEnvironment
      requirements predicates producedEnvironment)
    (fault : RequirementListFaults context callerEnvironment requirements
      failed) : False := by
  induction produces generalizing failed with
  | nil => cases fault
  | cons head _ induction =>
      cases fault with
      | head unavailable => exact head.excludes_unavailable unique unavailable
      | tail _ tailFault => exact induction tailFault

end RequirementsProduceEnvironment

/-- The call's signature requirements occur between the selected-result and
contextual-result coercion requirements, in their original order. -/
inductive DirectCallSignatureLayout (requirements : List RequirementId)
    (coercions : List CoercionStep) (signature : List RequirementId) : Prop where
  | intro {selected contextual : List CoercionStep}
      (path : coercions = selected ++ contextual)
      (ids : requirements = coercionRequirementIds selected ++ (signature ++ coercionRequirementIds contextual)) :
      DirectCallSignatureLayout requirements coercions signature

theorem DirectCallProducesEvidence.signatureLayout {c d ids path goals dict}
    (run : DirectCallProducesEvidence c d ids path goals dict) :
    ∃ signature, DirectCallSignatureLayout ids path signature ∧
      RequirementsProduceEnvironment c d signature goals dict := by
  cases run with
  | intro path ids produced => exact ⟨_, .intro path ids, produced⟩

theorem DirectCallSignatureLayout.of_nil_path {ids signature}
    (layout : DirectCallSignatureLayout ids [] signature) : signature = ids := by
  cases layout with
  | intro path ids =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp path.symm
    simpa [coercionRequirementIds] using ids.symm

private theorem DirectCallSignatureLayout.partition_perm {ids path signature}
    (layout : DirectCallSignatureLayout ids path signature) :
    ids.Perm (signature ++ coercionRequirementIds path) := by
  cases layout with
  | intro steps requirements =>
    rw [requirements, steps, coercionRequirementIds_append]
    exact List.perm_append_comm_assoc _ _ _

/-- Moving the boundary between the two coercion paths preserves each
signature ID's multiplicity, even if occurrence IDs repeat. -/
theorem DirectCallSignatureLayout.signature_perm {ids path first second}
    (a : DirectCallSignatureLayout ids path first) (b : DirectCallSignatureLayout ids path second) :
    first.Perm second :=
  (List.perm_append_right_iff _).mp (a.partition_perm.symm.trans b.partition_perm)

theorem RequirementsFault.failed_requirement {c d ids goals failed}
    (fault : RequirementsFault c d ids goals failed) :
    failed ∈ ids ∧ RequirementUnavailable c d failed := by
  induction fault with
  | head missing => exact ⟨.head _, missing⟩
  | tail _ _ ih => exact ⟨.tail _ ih.1, ih.2⟩

private theorem RequirementsProduceEnvironment.member_excludes_unavailable {c d ids goals dict failed}
    (produced : RequirementsProduceEnvironment c d ids goals dict) (unique : RequirementIdsUnique c)
    (member : failed ∈ ids) (unavailable : RequirementUnavailable c d failed) : False := by
  induction produced with
  | nil => cases member
  | cons head _ ih =>
    cases member with
    | head => exact head.excludes_unavailable unique unavailable
    | tail _ rest => exact ih rest

/-- Even with repeated occurrence IDs, two legal cuts leave the same multiset
of signature IDs. A unique ledger rules out an unavailable member of that multiset. -/
theorem DirectCallProducesEvidence.excludes_signature_fault {c d ids path goals dict signature failed}
    (produced : DirectCallProducesEvidence c d ids path goals dict) (unique : RequirementIdsUnique c)
    (layout : DirectCallSignatureLayout ids path signature) (fault : RequirementsFault c d signature goals failed) :
    False := by
  obtain ⟨_, closedLayout, closed⟩ := produced.signatureLayout
  obtain ⟨member, unavailable⟩ := fault.failed_requirement
  exact closed.member_excludes_unavailable unique ((layout.signature_perm closedLayout).mem_iff.mp member) unavailable

/-- A valid retained ledger row either closes to concrete assumption-free
evidence or exposes the exact structural reason why it is unavailable in the
caller dictionary. -/
theorem requirement_produces_or_unavailable
    {context : Context} {environment : EvidenceEnvironment}
    (ledger : RequirementLedgerWellFormed context)
    (environmentValid : environment.Valid
      context.signatures.resolutionRules)
    (id : RequirementId) :
    (∃ predicate evidence,
      RequirementProducesEvidence context environment id predicate evidence) ∨
      RequirementUnavailable context environment id := by
  rcases requirement_contains_or_missing context id with
    ⟨requirement, contains⟩ | missing
  · have retained_valid := ledger.entriesValid requirement contains.1
    cases retained_valid with
    | intro evidence_valid =>
        cases evidence_valid with
        | intro representation open_valid =>
            rcases EvidenceCloses.exists_or_fault environment _ with
              ⟨closedEvidence, closes⟩ | fault
            · left
              exact ⟨requirement.predicate, closedEvidence,
                .intro contains rfl representation
                  (.intro (.intro representation open_valid)) closes
                  (closes.preserves_valid environmentValid open_valid)⟩
            · exact .inr (.evidence contains representation fault)
  · exact .inr (.missing missing)

/-- Closing an arbitrary identity sequence either constructs its ordered
predicate/evidence environment or records the first unavailable identity. -/
theorem requirements_produce_or_list_fault
    {context : Context} {environment : EvidenceEnvironment}
    (ledger : RequirementLedgerWellFormed context)
    (environmentValid : environment.Valid
      context.signatures.resolutionRules)
    (requirements : List RequirementId) :
    (∃ predicates producedEnvironment,
      RequirementsProduceEnvironment context environment requirements
        predicates producedEnvironment) ∨
      ∃ failed, RequirementListFaults context environment requirements failed := by
  induction requirements with
  | nil => exact .inl ⟨[], [], .nil⟩
  | cons id ids induction =>
      rcases requirement_produces_or_unavailable ledger environmentValid id with
        ⟨predicate, evidence, head⟩ | unavailable
      · rcases induction with
          ⟨predicates, producedEnvironment, tail⟩ | ⟨failed, fault⟩
        · exact .inl ⟨predicate :: predicates,
            (predicate, evidence) :: producedEnvironment, .cons head tail⟩
        · exact .inr ⟨failed, .tail head fault⟩
      · exact .inr ⟨id, .head unavailable⟩

/-- A statically proved paired requirement spine either closes to its exact
predicate-indexed environment or faults at its first unavailable identity. -/
theorem requirements_produce_or_fault
    {context : Context} {environment : EvidenceEnvironment}
    (ledger : RequirementLedgerWellFormed context)
    (environmentValid : environment.Valid
      context.signatures.resolutionRules)
    {requirements : List RequirementId}
    {predicates : List ProgramPredicate}
    (proves : RequirementSequenceProves context requirements predicates) :
    (∃ producedEnvironment,
      RequirementsProduceEnvironment context environment requirements
        predicates producedEnvironment) ∨
      ∃ failed,
        RequirementsFault context environment requirements predicates failed := by
  induction proves with
  | nil => exact .inl ⟨[], .nil⟩
  | @cons id predicate ids predicates head tail induction =>
      rcases requirement_produces_or_unavailable ledger environmentValid id with
        ⟨actualPredicate, evidence, produces⟩ | unavailable
      · have predicate_eq : actualPredicate = predicate :=
          ledger.idsUnique.proves_predicate_eq produces.requirement_valid head
        subst actualPredicate
        rcases induction with
          ⟨producedEnvironment, tailProduces⟩ | ⟨failed, tailFault⟩
        · exact .inl ⟨(predicate, evidence) :: producedEnvironment,
            .cons produces tailProduces⟩
        · exact .inr ⟨failed, .tail produces tailFault⟩
      · exact .inr ⟨id, .head unavailable⟩

/-- The first source-ordered argument whose runtime shape differs from the
declared parameter type's, as `ValueRuntimeTypeMatches` compares them: a
fixed-width value is a word, so it passes at its own type.  A prefix that
passes is explicit. -/
inductive ValuesFirstTypeMismatch :
    List Value → List Ty → Ty → Ty → Prop where
  | head
      {value : Value} {values : List Value} {expected actual : Ty}
      {types : List Ty}
      (actual_type : ValueRuntimeType value actual)
      (different : runtimeType actual ≠ runtimeType expected) :
      ValuesFirstTypeMismatch (value :: values) (expected :: types)
        expected actual
  | tail
      {value : Value} {values : List Value} {expected : Ty}
      {types : List Ty} {failedExpected failedActual : Ty}
      (head_type : ValueRuntimeTypeMatches value expected)
      (tail_fault : ValuesFirstTypeMismatch values types
        failedExpected failedActual) :
      ValuesFirstTypeMismatch (value :: values) (expected :: types)
        failedExpected failedActual

def BooleanValue : Value → Prop
  | .bool _ => True
  | _ => False

def IntegerValue : Value → Prop
  | .integer _ => True
  | _ => False

def WordValue : Value → Prop
  | .word _ => True
  | _ => False

def NumericPair : Value → Value → Prop
  | .word _, .word _ => True
  | .integer _, .integer _ => True
  | _, _ => False

def WordPair : Value → Value → Prop
  | .word _, .word _ => True
  | _, _ => False

def BooleanPair : Value → Value → Prop
  | .bool _, .bool _ => True
  | _, _ => False

def CallableValue : Value → Prop
  | .closure _ | .global _ | .builtin _ => True
  | _ => False

def ConstructedValue : Value → Prop
  | .constructed _ _ => True
  | _ => False

def MappingValue : Value → Prop
  | .mapping _ _ _ => True
  | _ => False

inductive NumericBinaryOperator : Syntax.BinaryOp → Prop where
  | multiply : NumericBinaryOperator .multiply
  | divide : NumericBinaryOperator .divide
  | modulo : NumericBinaryOperator .modulo
  | add : NumericBinaryOperator .add
  | subtract : NumericBinaryOperator .subtract
  | bitAnd : NumericBinaryOperator .bitAnd
  | bitXor : NumericBinaryOperator .bitXor
  | bitOr : NumericBinaryOperator .bitOr
  | less : NumericBinaryOperator .less
  | greater : NumericBinaryOperator .greater
  | lessEqual : NumericBinaryOperator .lessEqual
  | greaterEqual : NumericBinaryOperator .greaterEqual

inductive WordBinaryOperator : Syntax.BinaryOp → Prop where
  | shiftLeft : WordBinaryOperator .shiftLeft
  | shiftRight : WordBinaryOperator .shiftRight
  | uncheckedAdd : WordBinaryOperator .uncheckedAdd
  | uncheckedSubtract : WordBinaryOperator .uncheckedSubtract
  | uncheckedMultiply : WordBinaryOperator .uncheckedMultiply
  | uncheckedDivide : WordBinaryOperator .uncheckedDivide
  | uncheckedModulo : WordBinaryOperator .uncheckedModulo

inductive LogicalBinaryOperator : Syntax.BinaryOp → Prop where
  | logicalAnd : LogicalBinaryOperator .logicalAnd
  | logicalOr : LogicalBinaryOperator .logicalOr

/-- A primitive unary operator has received a structurally wrong operand. -/
inductive UnaryPrimitiveOperandInvalid : Syntax.UnaryOp → Value → Prop where
  | logicalNot {input : Value}
      (invalid : ¬ BooleanValue input) :
      UnaryPrimitiveOperandInvalid .logicalNot input
  | bitNot {input : Value}
      (not_word : ¬ WordValue input)
      (not_integer : ¬ IntegerValue input) :
      UnaryPrimitiveOperandInvalid .bitNot input

/-- A strict primitive binary operator has received an invalid pair. -/
inductive BinaryPrimitiveOperandsInvalid :
    Syntax.BinaryOp → Value → Value → Prop where
  | numeric
      {operator : Syntax.BinaryOp} {left right : Value}
      (operator_class : NumericBinaryOperator operator)
      (invalid : ¬ NumericPair left right) :
      BinaryPrimitiveOperandsInvalid operator left right
  | word
      {operator : Syntax.BinaryOp} {left right : Value}
      (operator_class : WordBinaryOperator operator)
      (invalid : ¬ WordPair left right) :
      BinaryPrimitiveOperandsInvalid operator left right
  | logical
      {operator : Syntax.BinaryOp} {left right : Value}
      (operator_class : LogicalBinaryOperator operator)
      (invalid : ¬ BooleanPair left right) :
      BinaryPrimitiveOperandsInvalid operator left right

/-- A lazy Boolean operator cannot decide whether to select its right child. -/
inductive BinaryLeftOperandInvalid : Syntax.BinaryOp → Value → Prop where
  | logicalAnd {left : Value}
      (invalid : ¬ BooleanValue left) :
      BinaryLeftOperandInvalid .logicalAnd left
  | logicalOr {left : Value}
      (invalid : ¬ BooleanValue left) :
      BinaryLeftOperandInvalid .logicalOr left

/-- Source compound-assignment spelling translated to its primitive operator. -/
inductive AssignmentOperatorBinary :
    Syntax.ValueAssignOp → Syntax.BinaryOp → Prop where
  | add : AssignmentOperatorBinary .add .add
  | subtract : AssignmentOperatorBinary .subtract .subtract
  | multiply : AssignmentOperatorBinary .multiply .multiply
  | divide : AssignmentOperatorBinary .divide .divide
  | modulo : AssignmentOperatorBinary .modulo .modulo
  | bitAnd : AssignmentOperatorBinary .bitAnd .bitAnd
  | bitXor : AssignmentOperatorBinary .bitXor .bitXor
  | bitOr : AssignmentOperatorBinary .bitOr .bitOr
  | shiftLeft : AssignmentOperatorBinary .shiftLeft .shiftLeft
  | shiftRight : AssignmentOperatorBinary .shiftRight .shiftRight
  | uncheckedAdd : AssignmentOperatorBinary .uncheckedAdd .uncheckedAdd
  | uncheckedSubtract : AssignmentOperatorBinary .uncheckedSubtract .uncheckedSubtract
  | uncheckedMultiply : AssignmentOperatorBinary .uncheckedMultiply .uncheckedMultiply
  | uncheckedDivide : AssignmentOperatorBinary .uncheckedDivide .uncheckedDivide
  | uncheckedModulo : AssignmentOperatorBinary .uncheckedModulo .uncheckedModulo

inductive AssignmentOperandsInvalid :
    Syntax.ValueAssignOp → Option Value → Value → Prop where
  | uninitialized
      {operator : Syntax.ValueAssignOp} {right : Value}
      (not_equal : operator ≠ .equal) :
      AssignmentOperandsInvalid operator none right
  | compound
      {operator : Syntax.ValueAssignOp} {binary : Syntax.BinaryOp}
      {left right : Value}
      (corresponds : AssignmentOperatorBinary operator binary)
      (invalid : BinaryPrimitiveOperandsInvalid binary left right) :
      AssignmentOperandsInvalid operator (some left) right

/-- A compound assignment whose operation panics on its operands, at the
target's static type: an unchecked `/=` or `%=` by zero, or checked arithmetic
out of the target type's range. -/
inductive AssignmentOperandsPanic (targetType : TypeSystem.Ty) :
    Syntax.ValueAssignOp → Option Value → Value → UInt8 → Prop where
  | compound
      {operator : Syntax.ValueAssignOp} {binary : Syntax.BinaryOp}
      {left right : Value} {code : UInt8}
      (corresponds : AssignmentOperatorBinary operator binary)
      (panics : BinaryValuePanics (some targetType) binary left right code) :
      AssignmentOperandsPanic targetType operator (some left) right code

namespace AssignmentOperandsPanic

/-- Away from checked `+= -= *= /= %=` at a fixed-width integer target, a
compound assignment panics only by its primitive operation: an unchecked `/=` or
`%=` by zero. -/
theorem primitive_of_plain {targetType : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    {current : Option Value} {right : Value} {code : UInt8}
    (plain : ∀ type, targetType = .fixed type → ¬ FixedCheckedCompound operator)
    (panics : AssignmentOperandsPanic targetType operator current right code) :
    ∃ binary left, AssignmentOperatorBinary operator binary ∧ current = some left ∧
      BinaryPrimitivePanics binary left right code := by
  cases panics with
  | compound corresponds panics =>
    cases panics with
    | primitive panics => exact ⟨_, _, corresponds, rfl, panics⟩
    | fixed operand panics =>
      cases panics with
      | overflow kind =>
        cases Option.some.inj operand
        cases kind <;> cases corresponds
        · exact absurd .add (plain _ rfl)
        · exact absurd .subtract (plain _ rfl)
        · exact absurd .multiply (plain _ rfl)
      | divisionByZero kind | divisionOverflow kind =>
        cases Option.some.inj operand
        cases kind <;> cases corresponds
        · exact absurd .divide (plain _ rfl)
        · exact absurd .modulo (plain _ rfl)

/-- The primitive panics are panics at every target type. -/
theorem of_primitive {targetType : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    {binary : Syntax.BinaryOp} {left right : Value} {code : UInt8}
    (corresponds : AssignmentOperatorBinary operator binary)
    (panics : BinaryPrimitivePanics binary left right code) :
    AssignmentOperandsPanic targetType operator (some left) right code :=
  .compound corresponds (.primitive panics)

end AssignmentOperandsPanic

/-- Known primitive coercions reject only a wrong-shaped source value. -/
inductive PrimitiveCoercionInputInvalid : CoercionStep → Value → Prop where
  | integerToWord
      {step : CoercionStep} {input : Value}
      (source_eq : step.source = .integer)
      (target_eq : step.target = .word)
      (invalid : ¬ IntegerValue input) :
      PrimitiveCoercionInputInvalid step input
  | wordToInteger
      {step : CoercionStep} {input : Value}
      (source_eq : step.source = .word)
      (target_eq : step.target = .integer)
      (invalid : ¬ WordValue input) :
      PrimitiveCoercionInputInvalid step input

/-- A payload index is structurally past the end of its value list. -/
inductive ValueIndexMissing : List Value → Nat → Prop where
  | nil (index : Nat) : ValueIndexMissing [] index
  | tail {value : Value} {values : List Value} {index : Nat}
      (missing : ValueIndexMissing values index) :
      ValueIndexMissing (value :: values) (index + 1)

/-- A source function identity has no signature in the program catalog. -/
def FunctionSignatureMissing (program : Program)
    (id : Resolved.DeclarationId) : Prop :=
  ∀ signature, signature ∈ program.signatures.functions → signature.id ≠ id

/-- A source function identity has no body in the program body catalog. -/
def FunctionBodyMissing (program : Program)
    (id : Resolved.DeclarationId) : Prop :=
  ∀ definition, definition ∈ program.functions → definition.body.owner ≠ id

/-- No constructor catalog entry carries the retained constructor identity. -/
def ConstructorCatalogMissing (context : Context)
    (constructor : ProgramDataConstructorId) : Prop :=
  ∀ dataType, dataType ∈ context.signatures.dataTypes →
    ∀ signature, signature ∈ dataType.constructors →
      signature.id ≠ constructor

/-- One constructor identity has a unique catalog carrier.  Whole-program
well-formedness provides this fact; keeping it explicit also makes metadata
faults disjoint from a successful instantiation in forgeable catalogs. -/
structure UniqueConstructorCatalogEntry (context : Context)
    (constructor : ProgramDataConstructorId)
    (dataType : ProgramDataSignature)
    (signature : ProgramDataConstructorSignature) : Prop where
  data_mem : dataType ∈ context.signatures.dataTypes
  signature_mem : signature ∈ dataType.constructors
  id_eq : signature.id = constructor
  unique : ∀ otherData otherSignature,
    otherData ∈ context.signatures.dataTypes →
    otherSignature ∈ otherData.constructors →
    otherSignature.id = constructor →
    otherData = dataType ∧ otherSignature = signature

/-- First source-ordered mismatch between retained and expected type metadata. -/
inductive TypesFirstMismatch : List Ty → List Ty → Ty → Ty → Prop where
  | head
      {actual expected : Ty} {actuals expecteds : List Ty}
      (different : actual ≠ expected) :
      TypesFirstMismatch (actual :: actuals) (expected :: expecteds)
        expected actual
  | tail
      {type : Ty} {actuals expecteds : List Ty}
      {failedExpected failedActual : Ty}
      (fault : TypesFirstMismatch actuals expecteds failedExpected failedActual) :
      TypesFirstMismatch (type :: actuals) (type :: expecteds)
        failedExpected failedActual

/-- Exact, catalog-backed constructor metadata failures. -/
inductive ConstructorMetadataFaults (context : Context)
    (instantiation : DataConstructorInstantiation) : SemanticFault → Prop where
  | missing
      (absent : ConstructorCatalogMissing context instantiation.constructor) :
      ConstructorMetadataFaults context instantiation
        (.missingDeclaration instantiation.constructor.dataType)
  | owner
      {dataType : ProgramDataSignature}
      {signature : ProgramDataConstructorSignature}
      (entry : UniqueConstructorCatalogEntry context instantiation.constructor
        dataType signature)
      (different : signature.id.dataType ≠ dataType.id) :
      ConstructorMetadataFaults context instantiation
        (.missingDeclaration instantiation.constructor.dataType)
  | payloadArity
      {dataType : ProgramDataSignature}
      {signature : ProgramDataConstructorSignature}
      (entry : UniqueConstructorCatalogEntry context instantiation.constructor
        dataType signature)
      (mismatch : signature.payloadTypes.length ≠
        instantiation.payloadTypes.length) :
      ConstructorMetadataFaults context instantiation
        (.argumentArityMismatch signature.payloadTypes.length
          instantiation.payloadTypes.length)
  | payloadType
      {dataType : ProgramDataSignature}
      {signature : ProgramDataConstructorSignature}
      {expected actual : Ty}
      (entry : UniqueConstructorCatalogEntry context instantiation.constructor
        dataType signature)
      (mismatch : TypesFirstMismatch instantiation.payloadTypes
        (signature.payloadTypes.map
          (ParameterSubstitution.apply instantiation.parameterSubstitution))
        expected actual) :
      ConstructorMetadataFaults context instantiation
        (.typeMismatch expected actual)
  | resultType
      {dataType : ProgramDataSignature}
      {signature : ProgramDataConstructorSignature}
      (entry : UniqueConstructorCatalogEntry context instantiation.constructor
        dataType signature)
      (different : instantiation.resultType ≠
        Ty.nominal dataType.id
          (ParameterSubstitution.orderedArguments
            instantiation.parameterSubstitution dataType.parameters)) :
      ConstructorMetadataFaults context instantiation
        (.typeMismatch
          (Ty.nominal dataType.id
            (ParameterSubstitution.orderedArguments
              instantiation.parameterSubstitution dataType.parameters))
          instantiation.resultType)

/-- Static shape of the retained source spelling is inconsistent with its
resolved pattern program.  These premises inspect only pattern metadata; they
do not negate dynamic matching or statement evaluation. -/
inductive PatternMalformed (context : Context) : TypedMatchPattern → Prop where
  | source
      {pattern : TypedMatchPattern}
      (no_representation : ∀ rootArity,
        ¬ MatchPatternSourceRepresents context pattern.source
          pattern.resolution rootArity) :
      PatternMalformed context pattern
  | prefix
      {pattern : TypedMatchPattern} {rootArity : Nat}
      (source_represents : MatchPatternSourceRepresents context pattern.source
        pattern.resolution rootArity)
      (not_delimited :
        ¬ PatternInstructionSkips
          (matchPatternResolutionInstructions pattern.resolution rootArity) []) :
      PatternMalformed context pattern

/-- The first malformed ordered match arm.  Well-formed preceding arms must
have explicit semantic non-match derivations, preserving selection order. -/
inductive MatchCasesPatternFault (context : Context) (value : Value) :
    List TypedMatchCase → Prop where
  | head
      {arm : TypedMatchCase} {rest : List TypedMatchCase}
      (malformed : PatternMalformed context arm.pattern) :
      MatchCasesPatternFault context value (arm :: rest)
  | tail
      {arm : TypedMatchCase} {rest : List TypedMatchCase}
      (does_not_match : PatternDoesNotMatch context arm.pattern value)
      (fault : MatchCasesPatternFault context value rest) :
      MatchCasesPatternFault context value (arm :: rest)

/-- Values admitted by the closed Core-representable residualization boundary.
This is not the value domain of the general source runtime. -/
inductive RuntimeBoundaryAccepts : Value → Prop where
  | unit : RuntimeBoundaryAccepts .unit
  | bool (value : Bool) : RuntimeBoundaryAccepts (.bool value)
  | word (value : Core.Word) : RuntimeBoundaryAccepts (.word value)
  | product
      {left right : Value}
      (left_ok : RuntimeBoundaryAccepts left)
      (right_ok : RuntimeBoundaryAccepts right) :
      RuntimeBoundaryAccepts (.product left right)

/-- Positive structural rejection by the closed Core-representable
residualization boundary. Nominal, mapping, and function values remain valid
source-runtime values even though they cannot cross this narrower boundary. -/
inductive RuntimeBoundaryRejects : Value → Prop where
  | integer (value : Int) : RuntimeBoundaryRejects (.integer value)
  | string (bytes : Evm.Bytes) : RuntimeBoundaryRejects (.string bytes)
  | proxy (inner : Ty) : RuntimeBoundaryRejects (.proxy inner)
  | constructed (instantiation : DataConstructorInstantiation)
      (arguments : List Value) :
      RuntimeBoundaryRejects (.constructed instantiation arguments)
  | mapping (keyType valueType : Ty) (entries : List (Value × Value)) :
      RuntimeBoundaryRejects (.mapping keyType valueType entries)
  | closure (function : Closure) : RuntimeBoundaryRejects (.closure function)
  | global (function : GlobalFunction) : RuntimeBoundaryRejects (.global function)
  | builtin (function : BuiltinFunction) : RuntimeBoundaryRejects (.builtin function)
  | productLeft
      {left right : Value}
      (left_rejected : RuntimeBoundaryRejects left) :
      RuntimeBoundaryRejects (.product left right)
  | productRight
      {left right : Value}
      (left_ok : RuntimeBoundaryAccepts left)
      (right_rejected : RuntimeBoundaryRejects right) :
      RuntimeBoundaryRejects (.product left right)

/-! The shape evidence used by fault introduction is incompatible with the
corresponding successful primitive relations. -/

namespace UnaryPrimitiveOperandInvalid

theorem excludes_application
    {operator : Syntax.UnaryOp} {input : Value}
    (invalid : UnaryPrimitiveOperandInvalid operator input) :
    ¬ ∃ output, UnaryPrimitiveApplies operator input output := by
  rintro ⟨output, applies⟩
  cases invalid <;> cases applies <;>
    simp_all [BooleanValue, WordValue, IntegerValue]

/-- An invalid operand excludes the operation at any static operand type. -/
theorem excludes_value
    {operandType : Option TypeSystem.Ty} {operator : Syntax.UnaryOp} {input output : Value}
    (invalid : UnaryPrimitiveOperandInvalid operator input)
    (applies : UnaryValueApplies operandType operator input output) : False := by
  cases applies with
  | primitive _ applies => exact invalid.excludes_application ⟨output, applies⟩
  | fixed _ applies =>
    cases applies
    cases invalid with
    | bitNot not_word _ => exact not_word trivial

end UnaryPrimitiveOperandInvalid

namespace BinaryPrimitiveOperandsInvalid

theorem excludes_application
    {operator : Syntax.BinaryOp} {left right : Value}
    (invalid : BinaryPrimitiveOperandsInvalid operator left right) :
    ¬ ∃ output, BinaryPrimitiveApplies operator left right output := by
  rintro ⟨output, applies⟩
  cases invalid with
  | numeric operator_class invalid_pair =>
      cases operator_class <;> cases applies <;> simp_all [NumericPair]
  | word operator_class invalid_pair =>
      cases operator_class <;> cases applies <;> simp_all [WordPair]
  | logical operator_class invalid_pair =>
      cases operator_class <;> cases applies <;> simp_all [BooleanPair]

/-- Invalid operands exclude the operation at any static operand type. -/
theorem excludes_value
    {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp} {left right output : Value}
    (invalid : BinaryPrimitiveOperandsInvalid operator left right)
    (applies : BinaryValueApplies operandType operator left right output) : False := by
  cases applies with
  | primitive _ applies => exact invalid.excludes_application ⟨output, applies⟩
  | fixed _ applies =>
    have both := applies.evaluatesBoth
    obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, left = .word l ∧ right = .word r := by
      cases applies <;> exact ⟨_, _, rfl, rfl⟩
    cases invalid with
    | numeric _ invalid_pair => exact invalid_pair trivial
    | word _ invalid_pair => exact invalid_pair trivial
    | logical operator_class =>
      rcases both with strict | panicking
      · cases operator_class <;> cases strict
      · cases operator_class <;> cases panicking

/-- A panicking pair is well shaped, so it is not an invalid one. -/
theorem excludes_panic
    {operator : Syntax.BinaryOp} {left right : Value} {code : UInt8}
    (invalid : BinaryPrimitiveOperandsInvalid operator left right)
    (panics : BinaryPrimitivePanics operator left right code) : False := by
  cases panics <;> cases invalid with
  | numeric operator_class => cases operator_class
  | word _ invalid_pair => exact invalid_pair trivial
  | logical operator_class => cases operator_class

/-- A pair that panics at any static operand type is not an invalid one. -/
theorem excludes_value_panic
    {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp} {left right : Value} {code : UInt8}
    (invalid : BinaryPrimitiveOperandsInvalid operator left right)
    (panics : BinaryValuePanics operandType operator left right code) : False := by
  cases panics with
  | primitive panics => exact invalid.excludes_panic panics
  | fixed _ panics =>
    cases panics with
    | overflow kind | divisionByZero kind | divisionOverflow kind =>
      cases invalid with
      | numeric _ invalid_pair => exact invalid_pair trivial
      | word _ invalid_pair => exact invalid_pair trivial
      | logical operator_class => cases operator_class <;> cases kind

end BinaryPrimitiveOperandsInvalid

namespace PrimitiveCoercionInputInvalid

theorem excludes_application
    {step : CoercionStep} {input : Value}
    (invalid : PrimitiveCoercionInputInvalid step input) :
    ¬ ∃ output, PrimitiveCoercionApplies step input output := by
  rintro ⟨output, applies⟩
  cases invalid <;> cases applies <;>
    simp_all [IntegerValue, WordValue, Ty.integer, Ty.word]

end PrimitiveCoercionInputInvalid

namespace RuntimeBoundaryAccepts

theorem excludes_rejection
    {value : Value} (accepted : RuntimeBoundaryAccepts value) :
    ¬ RuntimeBoundaryRejects value := by
  intro rejected
  induction accepted with
  | unit | bool | word => cases rejected
  | product left_ok right_ok left_induction right_induction =>
      cases rejected with
      | productLeft left_rejected => exact left_induction left_rejected
      | productRight _ right_rejected => exact right_induction right_rejected

end RuntimeBoundaryAccepts

namespace ExpressionEvaluates

/-- A successful expression evaluation cannot simultaneously claim that its
root occurrence is absent.  This is the first success/fault exclusion fact
and applies equally to ordinary forms and generalized-local materialization. -/
theorem excludes_missing
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment}
    {before after : Heap} {id : ExpressionId} {value : Value}
    (evaluation : ExpressionEvaluates program context evidence source
      environment before id value after) :
    ¬ ExpressionMissing source id := by
  intro missing
  rcases evaluation.contains with ⟨node, contains⟩
  exact ExpressionAbsentIn.excludes_contains missing contains

end ExpressionEvaluates

/-! ## Faulting big-step relations -/

set_option maxHeartbeats 1200000 in
mutual

  /-- Fault while evaluating one expression occurrence. -/
  inductive ExpressionFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionId → SemanticFault → Heap → Prop where
    | missing
        {context evidence source environment heap id}
        (absent : ExpressionMissing source id) :
        ExpressionFaults program context evidence source environment heap id
          (.missingExpression id) heap
    | form
        {context evidence source environment before after id node reason}
        (contains : ContainsExpression source id node)
        (fault : ExpressionFormFaults program context evidence source environment
          before node.form node.requirements node.coercions reason after) :
        ExpressionFaults program context evidence source environment before id
          reason after
    | coercion
        {context evidence source environment before middle after id node raw reason}
        (contains : ContainsExpression source id node)
        (form : ExpressionFormEvaluates program context evidence source environment
          before node.form node.requirements node.coercions raw middle)
        (fault : CoercionPathFaults program context evidence middle node.coercions
          raw reason after) :
        ExpressionFaults program context evidence source environment before id
          reason after
    | generalizedLocalRequirement
        {context evidence source environment heap id node name binder owned
          location cell function substitution failed}
        (contains : ContainsExpression source id node)
        (form_eq : node.form = .reference name (.local binder))
        (layout : OrdinaryRequirementLayout node.requirements node.coercions
          owned)
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads heap location cell)
        (descriptor : cell.generalized = some function)
        (context_fields : RuntimeContextFields function.definitionContext
          context)
        (selection : LocalSchemeRuntimeSelection context function.binder
          node.rawType owned substitution)
        (fault : RequirementsFault context evidence owned
          (instantiateLocalSchemePredicates substitution function.binder)
          failed) :
        ExpressionFaults program context evidence source environment heap id
          (.unsatisfiedRequirement failed) heap
    | generalizedLocalCoercion
        {context evidence source environment before after id node name binder
          owned location cell function substitution produced reason}
        (contains : ContainsExpression source id node)
        (form_eq : node.form = .reference name (.local binder))
        (layout : OrdinaryRequirementLayout node.requirements node.coercions
          owned)
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads before location cell)
        (descriptor : cell.generalized = some function)
        (context_fields : RuntimeContextFields function.definitionContext
          context)
        (instantiation : LocalSchemeRuntimeInstantiation context evidence
          function.binder node.rawType owned substitution produced)
        (fault : CoercionPathFaults program context evidence before
          node.coercions
          (.closure (function.instantiate substitution
            (produced ++ evidence.applySubstitution substitution)))
          reason after) :
        ExpressionFaults program context evidence source environment before id
          reason after

  /-- Fault in the raw form, before the occurrence's result coercion path. -/
  inductive ExpressionFormFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionForm → List RequirementId →
        List CoercionStep → SemanticFault → Heap → Prop where
    | integerRequirement
        {context evidence source environment heap literal resolution requirements
          coercions}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (fault : RequirementUnavailable context evidence resolution.requirement) :
        ExpressionFormFaults program context evidence source environment heap
          (.integerLiteral literal resolution) requirements coercions
          (.unsatisfiedRequirement resolution.requirement) heap
    | localUnbound
        {context evidence source environment heap name binder requirements coercions
          owned}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (unbound : environment.Unbound binder) :
        ExpressionFormFaults program context evidence source environment heap
          (.reference name (.local binder)) requirements coercions
          (.unboundLocal binder) heap
    | localDangling
        {context evidence source environment heap name binder requirements coercions
          owned location}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (lookup : Environment.LooksUp environment binder location)
        (dangling : heap.Dangling location) :
        ExpressionFormFaults program context evidence source environment heap
          (.reference name (.local binder)) requirements coercions
          (.danglingLocation location) heap
    | localUninitialized
        {context evidence source environment heap name binder requirements coercions
          owned location cell}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads heap location cell)
        (descriptor_empty : cell.generalized = none)
        (empty : cell.value = none)
        (not_mapping : ¬ ∃ keyType valueType, cell.type = .mapping keyType valueType) :
        ExpressionFormFaults program context evidence source environment heap
          (.reference name (.local binder)) requirements coercions
          (.uninitializedLocation location) heap
    | declarationRequirement
        {context evidence source environment heap name instantiation requirements
          coercions owned failed}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (fault : RequirementListFaults context evidence owned failed) :
        ExpressionFormFaults program context evidence source environment heap
          (.reference name (.declaration instantiation)) requirements coercions
          (.unsatisfiedRequirement failed) heap
    | group
        {context evidence source environment before after inner requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before inner reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.group inner) requirements coercions reason after
    | stringPrimArguments
        {context evidence source environment before after op arguments requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (children : ExpressionsFault program context evidence source environment before arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.stringPrim op arguments) requirements coercions reason after
    | stringPrimHalts
        {context evidence source environment before middle after op arguments requirements coercions values reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (children : ExpressionsEvaluate program context evidence source environment before arguments values middle)
        (halt : StringPrim.Halts op values middle reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.stringPrim op arguments) requirements coercions reason after
    | tuple
        {context evidence source environment before after elements requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionsFault program context evidence source environment
          before elements reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.tuple elements) requirements coercions reason after
    | unaryOperand
        {context evidence source environment before after operator operand
          requirements coercions owned reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (fault : ExpressionFaults program context evidence source environment
          before operand reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.unary operator operand) requirements coercions reason after
    | unaryApply
        {context evidence source environment before middle after operator operand
          requirements coercions owned input reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (operand_evaluates : ExpressionEvaluates program context evidence source
          environment before operand input middle)
        (fault : UnaryOperationFaults program context evidence middle operator
          owned input reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.unary operator operand) requirements coercions reason after
    | binaryLeft
        {context evidence source environment before after left operator right
          requirements coercions owned reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (fault : ExpressionFaults program context evidence source environment
          before left reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.binary left operator right) requirements coercions reason after
    | binaryLeftOperand
        {context evidence source environment before after left operator right
          requirements coercions owned leftValue}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (left_evaluates : ExpressionEvaluates program context evidence source
          environment before left leftValue after)
        (invalid : BinaryLeftOperandInvalid operator leftValue) :
        ExpressionFormFaults program context evidence source environment before
          (.binary left operator right) requirements coercions
          (.invalidBinaryOperands operator) after
    | binaryRight
        {context evidence source environment before leftHeap after left operator
          right requirements coercions owned leftValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (left_evaluates : ExpressionEvaluates program context evidence source
          environment before left leftValue leftHeap)
        (evaluate_right : EvaluatesRightOperand operator leftValue)
        (fault : ExpressionFaults program context evidence source environment
          leftHeap right reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.binary left operator right) requirements coercions reason after
    | binaryApply
        {context evidence source environment before leftHeap rightHeap after left
          operator right requirements coercions owned leftValue rightValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (left_evaluates : ExpressionEvaluates program context evidence source
          environment before left leftValue leftHeap)
        (evaluate_right : EvaluatesRightOperand operator leftValue)
        (right_evaluates : ExpressionEvaluates program context evidence source
          environment leftHeap right rightValue rightHeap)
        (fault : BinaryOperationFaults program context evidence rightHeap operator
          (operandType? source left) owned leftValue rightValue reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.binary left operator right) requirements coercions reason after
    | conditionalCondition
        {context evidence source environment before after condition thenBranch
          elseBranch requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before condition reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          reason after
    | conditionalType
        {context evidence source environment before after condition thenBranch
          elseBranch requirements coercions value actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition value after)
        (not_boolean : ¬ BooleanValue value)
        (actual_type : ValueRuntimeType value actual) :
        ExpressionFormFaults program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          (.typeMismatch .bool actual) after
    | conditionalTrueBranch
        {context evidence source environment before middle after condition
          thenBranch elseBranch requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) middle)
        (fault : ExpressionFaults program context evidence source environment
          middle thenBranch reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          reason after
    | conditionalFalseBranch
        {context evidence source environment before middle after condition
          thenBranch elseBranch requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) middle)
        (fault : ExpressionFaults program context evidence source environment
          middle elseBranch reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          reason after
    | directCalleeMissing
        {context evidence source environment heap callee arguments instantiation
          requirements coercions}
        (absent : ExpressionMissing source callee) :
        ExpressionFormFaults program context evidence source environment heap
          (.call callee arguments (.declaration instantiation)) requirements
          coercions (.missingExpression callee) heap
    | directArguments
        {context evidence source environment before after callee arguments
          instantiation requirements coercions calleeNode name reason}
        (callee_contains : ContainsExpression source callee calleeNode)
        (callee_form : calleeNode.form =
          .reference name (.declaration instantiation))
        (fault : ExpressionsFault program context evidence source environment
          before arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.declaration instantiation)) requirements
          coercions reason after
    | directRequirements
        {context evidence source environment before after callee arguments
          instantiation requirements coercions argumentValues signature failed}
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues after)
        (layout : DirectCallSignatureLayout requirements coercions signature)
        (fault : RequirementsFault context evidence signature
          instantiation.predicates failed) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.declaration instantiation)) requirements
          coercions (.unsatisfiedRequirement failed) after
    | directApply
        {context evidence source environment before argumentsHeap after callee
          arguments instantiation requirements coercions argumentValues
          calleeEvidence reason}
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (call_evidence : DirectCallProducesEvidence context evidence requirements
          coercions instantiation.predicates calleeEvidence)
        (fault : CallableFaults program context evidence calleeEvidence
          argumentsHeap (.global ⟨instantiation, calleeEvidence⟩) argumentValues
          reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.declaration instantiation)) requirements
          coercions reason after
    | builtinArguments
        {context evidence source environment before after callee
          arguments function requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionsFault program context evidence source environment
          before arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.builtinFunction function)) requirements
          coercions reason after
    | builtinApply
        {context evidence source environment before argumentsHeap after
          callee arguments function requirements coercions argumentValues reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (fault : CallableFaults program context evidence [] argumentsHeap
          (.builtin ⟨function⟩) argumentValues reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.builtinFunction function)) requirements
          coercions reason after
    | indirectCallee
        {context evidence source environment before after callee arguments metadata
          requirements coercions reason}
        (fault : ExpressionFaults program context evidence source environment
          before callee reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          reason after
    | indirectNotCallable
        {context evidence source environment before after callee arguments metadata
          requirements coercions callable}
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable after)
        (not_callable : ¬ CallableValue callable) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          .notCallable after
    | indirectArguments
        {context evidence source environment before calleeHeap after callee arguments
          metadata requirements coercions callable reason}
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable calleeHeap)
        (callable_shape : CallableValue callable)
        (fault : ExpressionsFault program context evidence source environment
          calleeHeap arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          reason after
    | indirectSourceArity
        {context evidence source environment before calleeHeap argumentsHeap callee
          arguments metadata requirements coercions callable argumentValues}
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable calleeHeap)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment calleeHeap arguments argumentValues argumentsHeap)
        (mismatch : metadata.argumentCount ≠ arguments.length) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          (.argumentArityMismatch metadata.argumentCount arguments.length)
          argumentsHeap
    | indirectArgumentCoercion
        {context evidence source environment before calleeHeap argumentHeap after
          callee arguments metadata requirements coercions callable argumentValues
          packed reason}
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable calleeHeap)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment calleeHeap arguments argumentValues argumentHeap)
        (source_arity : arguments.length = metadata.argumentCount)
        (pack : ValuesPack argumentValues packed)
        (fault : CoercionPathFaults program context evidence argumentHeap
          metadata.argumentCoercions packed reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          reason after
    | indirectApply
        {context evidence source environment before calleeHeap argumentHeap
          coercedHeap after callee arguments metadata requirements coercions
          callable argumentValues packed coerced appliedArguments reason
          invocationEvidence}
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable calleeHeap)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment calleeHeap arguments argumentValues argumentHeap)
        (pack_before : ValuesPack argumentValues packed)
        (argument_coercions : CoercionPathExecutes program context evidence
          argumentHeap metadata.argumentCoercions packed coerced coercedHeap)
        (pack_after : ValuesPack appliedArguments coerced)
        (source_arity : arguments.length = metadata.argumentCount)
        (applied_arity : appliedArguments.length = metadata.argumentCount)
        (fault : CallableFaults program context evidence invocationEvidence
          coercedHeap callable appliedArguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          reason after
    | constructorArgument
        {context evidence source environment before after instantiation arguments
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionsFault program context evidence source environment
          before arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.constructor instantiation arguments) requirements coercions reason after
    | constructorMetadata
        {context evidence source environment heap instantiation arguments
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ConstructorMetadataFaults context instantiation reason) :
        ExpressionFormFaults program context evidence source environment heap
          (.constructor instantiation arguments) requirements coercions
          reason heap
    | memberBase
        {context evidence source environment before after base name index
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.member base name index) requirements coercions reason after
    | memberShape
        {context evidence source environment before after base name index
          requirements coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base value after)
        (not_constructed : ¬ ConstructedValue value) :
        ExpressionFormFaults program context evidence source environment before
          (.member base name index) requirements coercions .invalidProjection after
    | memberIndex
        {context evidence source environment before after base name index
          requirements coercions instantiation arguments}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.constructed instantiation arguments) after)
        (missing : ValueIndexMissing arguments index) :
        ExpressionFormFaults program context evidence source environment before
          (.member base name index) requirements coercions .invalidProjection after
    | indexBase
        {context evidence source environment before after base index requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.index base index) requirements coercions reason after
    | indexKey
        {context evidence source environment before middle after base index
          requirements coercions baseValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (fault : ExpressionFaults program context evidence source environment
          middle index reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.index base index) requirements coercions reason after
    | indexShape
        {context evidence source environment before middle after base index
          requirements coercions baseValue key}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index key after)
        (not_mapping : ¬ MappingValue baseValue) :
        ExpressionFormFaults program context evidence source environment before
          (.index base index) requirements coercions .invalidProjection after
    | indexKeyType
        {context evidence source environment before middle after base index
          requirements coercions keyType valueType entries key actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.mapping keyType valueType entries) middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index key after)
        (actual_type : ValueRuntimeType key actual)
        (mismatch : runtimeType actual ≠ runtimeType keyType) :
        ExpressionFormFaults program context evidence source environment before
          (.index base index) requirements coercions
          (.typeMismatch keyType (runtimeType actual)) after
    | indexDefaultUnavailable
        {context evidence source environment before middle after base index
          requirements coercions keyType valueType entries key}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.mapping keyType valueType entries) middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index key after)
        (key_type : ValueRuntimeTypeMatches key keyType)
        (absent : MappingAbsent key entries)
        (not_defaultable : ¬ Defaultable valueType) :
        ExpressionFormFaults program context evidence source environment before
          (.index base index) requirements coercions
          (.missingMappingDefault valueType) after
    | newArrayLength
        {context evidence source environment before after element length
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before length reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.newArray element length) requirements coercions reason after
    | newArrayLengthType
        {context evidence source environment before after element length
          requirements coercions value actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (length_evaluates : ExpressionEvaluates program context evidence source
          environment before length value after)
        (not_word : ¬ WordValue value)
        (actual_type : ValueRuntimeType value actual) :
        ExpressionFormFaults program context evidence source environment before
          (.newArray element length) requirements coercions
          (.typeMismatch (.fixed .uint256) actual) after
    /-- `new T[](n)` from the length limit on panics with `0x41`, as std's
    allocation check does. -/
    | newArrayTooLong
        {context evidence source environment before after element length
          requirements coercions count}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (length_evaluates : ExpressionEvaluates program context evidence source
          environment before length (.word count) after)
        (too_long : newArrayLengthLimit ≤ count.val) :
        ExpressionFormFaults program context evidence source environment before
          (.newArray element length) requirements coercions (.panic 0x41) after
    | arrayLengthBase
        {context evidence source environment before after base requirements coercions
          reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayLength base) requirements coercions reason after
    | arrayIndexBase
        {context evidence source environment before after base index requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayIndex base index) requirements coercions reason after
    | arrayIndexIndex
        {context evidence source environment before middle after base index
          requirements coercions baseValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (fault : ExpressionFaults program context evidence source environment
          middle index reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayIndex base index) requirements coercions reason after
    | arrayIndexType
        {context evidence source environment before middle after base index
          requirements coercions baseValue value actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index value after)
        (not_word : ¬ WordValue value)
        (actual_type : ValueRuntimeType value actual) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayIndex base index) requirements coercions
          (.typeMismatch .word actual) after
    /-- `a[i]` from the array's or the slice's length on panics with `0x32`, as
    std's bounds checks do. -/
    | arrayIndexOutOfBounds
        {context evidence source environment before middle after base index
          requirements coercions baseValue position}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (out_of_bounds : ViewOutOfBounds after baseValue position.val) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayIndex base index) requirements coercions (.panic 0x32) after
    | arrayLiteralElements
        {context evidence source environment before after element elements
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionsFault program context evidence source environment
          before elements reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arrayLiteral element elements) requirements coercions reason after
    | arraySliceBase
        {context evidence source environment before after base start stop requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arraySlice base start stop) requirements coercions reason after
    | arraySliceBounds
        {context evidence source environment before middle after base start stop
          requirements coercions baseValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (fault : ExpressionsFault program context evidence source environment
          middle (start.toList ++ stop.toList) reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.arraySlice base start stop) requirements coercions reason after
    | arraySliceBoundType
        {context evidence source environment before middle after base start stop
          requirements coercions baseValue bounds value actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (bounds_evaluate : ExpressionsEvaluate program context evidence source
          environment middle (start.toList ++ stop.toList) bounds after)
        (member : value ∈ bounds)
        (not_word : ¬ WordValue value)
        (actual_type : ValueRuntimeType value actual) :
        ExpressionFormFaults program context evidence source environment before
          (.arraySlice base start stop) requirements coercions
          (.typeMismatch (.fixed .uint256) actual) after
    /-- A slice whose first position passes its last, or whose last passes the
    base's length, panics with `0x32`, as std's `sliceRange` does. -/
    | arraySliceOutOfBounds
        {context evidence source environment before middle after base start stop
          requirements coercions baseValue bounds count first last}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (bounds_evaluate : ExpressionsEvaluate program context evidence source
          environment middle (start.toList ++ stop.toList) bounds after)
        (counted : ViewLength after baseValue count)
        (chosen : SliceBounds count start stop bounds first last)
        (out_of_bounds : last < first ∨ count < last) :
        ExpressionFormFaults program context evidence source environment before
          (.arraySlice base start stop) requirements coercions (.panic 0x32) after
    | toArraySlice
        {context evidence source environment before after element slice requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before slice reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.toArray element slice) requirements coercions reason after
    | elementRefBase
        {context evidence source environment before after base index requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before base reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.elementRef base index) requirements coercions reason after
    | elementRefIndex
        {context evidence source environment before middle after base index
          requirements coercions baseValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (fault : ExpressionFaults program context evidence source environment
          middle index reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.elementRef base index) requirements coercions reason after
    | elementRefIndexType
        {context evidence source environment before middle after base index
          requirements coercions baseValue value actual}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index value after)
        (not_word : ¬ WordValue value)
        (actual_type : ValueRuntimeType value actual) :
        ExpressionFormFaults program context evidence source environment before
          (.elementRef base index) requirements coercions
          (.typeMismatch .word actual) after
    /-- `lidx(a, i)` from the array's length on panics with `0x32`, as std's
    `LValueIdxAccess` does. -/
    | elementRefOutOfBounds
        {context evidence source environment before middle after base index
          requirements coercions baseValue position}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (out_of_bounds : ViewOutOfBounds after baseValue position.val) :
        ExpressionFormFaults program context evidence source environment before
          (.elementRef base index) requirements coercions (.panic 0x32) after
    | memrefLoadReference
        {context evidence source environment before after reference requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before reference reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.memrefLoad reference) requirements coercions reason after
    | memrefStoreReference
        {context evidence source environment before after reference value requirements
          coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (fault : ExpressionFaults program context evidence source environment
          before reference reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.memrefStore reference value) requirements coercions reason after
    | memrefStoreValue
        {context evidence source environment before middle after reference value
          requirements coercions referenceValue reason}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (reference_evaluates : ExpressionEvaluates program context evidence source
          environment before reference referenceValue middle)
        (fault : ExpressionFaults program context evidence source environment
          middle value reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.memrefStore reference value) requirements coercions reason after
    /-- A trait's method called by its name faults with its first faulting
    argument, as a direct call does. -/
    | methodCallArguments
        {context evidence source environment before after trait method typeArguments
          arguments requirements coercions owned reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (fault : ExpressionsFault program context evidence source environment
          before arguments reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.methodCall trait method typeArguments arguments) requirements coercions reason after
    /-- Its arguments evaluated, it faults with the first of its own
    requirements that closes to no evidence, as an operator's method does
    (`BinaryOperationFaults.requirement`). -/
    | methodCallRequirement
        {context evidence source environment before after trait method typeArguments
          arguments requirements coercions owned argumentValues failed}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues after)
        (fault : RequirementListFaults context evidence owned failed) :
        ExpressionFormFaults program context evidence source environment before
          (.methodCall trait method typeArguments arguments) requirements coercions
          (.unsatisfiedRequirement failed) after
    /-- Its arguments evaluated, it faults with the selected method's body's
    fault, as an operator's method does (`BinaryOperationFaults.method`). The
    selection's trait name is left free, as in `ExpressionFormEvaluates.methodCall`:
    under typing the trait is the call's own
    (`MethodSelected.trait_of_methodProfile`). -/
    | methodCallBody
        {context evidence source environment before argumentsHeap after trait method
          typeArguments arguments requirements coercions owned argumentValues traitName
          bodyInstance calleeEvidence reason}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (selected : MethodSelected program context evidence traitName method
          typeArguments owned bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence argumentsHeap
          argumentValues reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.methodCall trait method typeArguments arguments) requirements coercions reason after
    /-- A literal that its type's `fromInteger` makes at run time faults where
    its requirement is unavailable, as `integerLiteral` does. -/
    | fromIntegerRequirement
        {context evidence source environment heap literal resolution requirements
          coercions}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (runtime : resolution.constant = none)
        (fault : RequirementUnavailable context evidence resolution.requirement) :
        ExpressionFormFaults program context evidence source environment heap
          (.fromIntegerLiteral literal resolution) requirements coercions
          (.unsatisfiedRequirement resolution.requirement) heap
    /-- At a type that is no builtin integer type, it faults with the body of
    the `fromInteger` its requirement selects. A literal with a constant never
    faults: only one at a type parameter of its body runs at run time. -/
    | fromIntegerBody
        {context evidence source environment before after literal resolution
          requirements coercions bodyInstance calleeEvidence reason}
        {integer : Int}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (meaning : SignedLiteralDenotes literal resolution.rawValue integer)
        (target : ¬ resolution.targetType.IntegerLiteralCarrier)
        (runtime : resolution.constant = none)
        (selected : FromIntegerMethodSelected program context evidence
          resolution.requirement resolution.targetType bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence before
          [.integer integer] reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.fromIntegerLiteral literal resolution) requirements coercions reason
          after
    /-- `Int.fromInteger(argument)` faults with its argument's fault. -/
    | fromIntegerArgument
        {context evidence source environment before after argument target requirement
          requirements coercions reason}
        (layout : OrdinaryRequirementLayout requirements coercions [requirement])
        (fault : ExpressionFaults program context evidence source environment
          before argument reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.fromInteger argument target) requirements coercions reason after
    /-- Its argument evaluated, it faults where its requirement is unavailable, as a literal
    that its type's `fromInteger` makes does. -/
    | fromIntegerUnavailable
        {context evidence source environment before after argument target requirement
          requirements coercions argumentValue}
        (layout : OrdinaryRequirementLayout requirements coercions [requirement])
        (argument_evaluates : ExpressionEvaluates program context evidence source
          environment before argument argumentValue after)
        (fault : RequirementUnavailable context evidence requirement) :
        ExpressionFormFaults program context evidence source environment before
          (.fromInteger argument target) requirements coercions
          (.unsatisfiedRequirement requirement) after
    /-- At a type that is no builtin integer type, its argument evaluated, it faults with the
    body of the `fromInteger` its requirement selects. -/
    | fromIntegerMethodBody
        {context evidence source environment before middle after argument target requirement
          requirements coercions bodyInstance calleeEvidence reason}
        {integer : Int}
        (layout : OrdinaryRequirementLayout requirements coercions [requirement])
        (argument_evaluates : ExpressionEvaluates program context evidence source
          environment before argument (.integer integer) middle)
        (target_kind : ¬ target.IntegerLiteralCarrier)
        (selected : FromIntegerMethodSelected program context evidence requirement target
          bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence middle
          [.integer integer] reason after) :
        ExpressionFormFaults program context evidence source environment before
          (.fromInteger argument target) requirements coercions reason after

  /-- First fault in a left-to-right expression vector. -/
  inductive ExpressionsFault (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List ExpressionId → SemanticFault → Heap → Prop where
    | head
        {context evidence source environment before after expression expressions
          reason}
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        ExpressionsFault program context evidence source environment before
          (expression :: expressions) reason after
    | tail
        {context evidence source environment before middle after expression
          expressions value reason}
        (head : ExpressionEvaluates program context evidence source environment
          before expression value middle)
        (fault : ExpressionsFault program context evidence source environment
          middle expressions reason after) :
        ExpressionsFault program context evidence source environment before
          (expression :: expressions) reason after

  /-- Primitive/method-selected unary application fault. -/
  inductive UnaryOperationFaults (program : Program) :
      Context → EvidenceEnvironment → Heap → Syntax.UnaryOp →
        List RequirementId → Value → SemanticFault → Heap → Prop where
    | primitive
        {context evidence heap operator input}
        (invalid : UnaryPrimitiveOperandInvalid operator input) :
        UnaryOperationFaults program context evidence heap operator [] input
          (.invalidUnaryOperand operator) heap
    | requirement
        {context evidence heap operator requirements input failed}
        (fault : RequirementListFaults context evidence requirements failed) :
        UnaryOperationFaults program context evidence heap operator requirements
          input (.unsatisfiedRequirement failed) heap
    | method
        {context evidence before after operator requirements input traitName
          methodName bodyInstance calleeEvidence reason}
        (dispatch : UnaryTraitDispatch operator traitName methodName)
        (selected : OperatorMethodSelected program context evidence traitName
          methodName requirements bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence before [input]
          reason after) :
        UnaryOperationFaults program context evidence before operator requirements
          input reason after

  /-- Primitive/method-selected strict binary application fault. The operands'
  static type (`operandType? source left`) chooses the panics of checked
  arithmetic on the fixed-width integer types. -/
  inductive BinaryOperationFaults (program : Program) :
      Context → EvidenceEnvironment → Heap → Syntax.BinaryOp → Option TypeSystem.Ty →
        List RequirementId → Value → Value → SemanticFault → Heap → Prop where
    | primitive
        {context evidence heap operator operandType left right}
        (invalid : BinaryPrimitiveOperandsInvalid operator left right) :
        BinaryOperationFaults program context evidence heap operator operandType [] left right
          (.invalidBinaryOperands operator) heap
    | panic
        {context evidence heap operator operandType left right code}
        (panics : BinaryValuePanics operandType operator left right code) :
        BinaryOperationFaults program context evidence heap operator operandType [] left right
          (.panic code) heap
    | requirement
        {context evidence heap operator operandType requirements left right failed}
        (fault : RequirementListFaults context evidence requirements failed) :
        BinaryOperationFaults program context evidence heap operator operandType requirements
          left right (.unsatisfiedRequirement failed) heap
    | method
        {context evidence before after operator operandType requirements left right traitName
          methodName bodyInstance calleeEvidence reason}
        (dispatch : BinaryTraitDispatch operator traitName methodName)
        (selected : OperatorMethodSelected program context evidence traitName
          methodName requirements bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence before [left, right]
          reason after) :
        BinaryOperationFaults program context evidence before operator operandType requirements
          left right reason after

  /-- Fault in one evidence-checked coercion edge. -/
  inductive CoercionStepFaults (program : Program) :
      Context → EvidenceEnvironment → Heap → CoercionStep → Value →
        SemanticFault → Heap → Prop where
    | requirement
        {context evidence heap step input failed}
        (fault : RequirementListFaults context evidence step.requirements failed) :
        CoercionStepFaults program context evidence heap step input
          (.unsatisfiedRequirement failed) heap
    | primitiveInput
        {context evidence heap step input actual}
        (no_source_method : ∀ bodyInstance calleeEvidence,
          ¬ OperatorMethodSelected program context evidence "Coerce" "coerce"
            step.requirements bodyInstance calleeEvidence)
        (invalid : PrimitiveCoercionInputInvalid step input)
        (actual_type : ValueRuntimeType input actual) :
        CoercionStepFaults program context evidence heap step input
          (.typeMismatch step.source actual) heap
    | method
        {context evidence before after step input bodyInstance calleeEvidence reason}
        (selected : OperatorMethodSelected program context evidence "Coerce"
          "coerce" step.requirements bodyInstance calleeEvidence)
        (fault : BodyFaults program bodyInstance calleeEvidence before [input]
          reason after) :
        CoercionStepFaults program context evidence before step input reason after

  /-- First fault in a retained coercion path. -/
  inductive CoercionPathFaults (program : Program) :
      Context → EvidenceEnvironment → Heap → List CoercionStep → Value →
        SemanticFault → Heap → Prop where
    | head
        {context evidence before after step steps input reason}
        (fault : CoercionStepFaults program context evidence before step input
          reason after) :
        CoercionPathFaults program context evidence before (step :: steps) input
          reason after
    | tail
        {context evidence before middle after step steps input converted reason}
        (head : CoercionStepExecutes program context evidence before step input
          converted middle)
        (fault : CoercionPathFaults program context evidence middle steps converted
          reason after) :
        CoercionPathFaults program context evidence before (step :: steps) input
          reason after

  /-- Fault while applying an already evaluated callee. -/
  inductive CallableFaults (program : Program) :
      Context → EvidenceEnvironment → EvidenceEnvironment → Heap →
        Value → List Value → SemanticFault → Heap → Prop where
    | notCallable
        {context callerEvidence invocationEvidence heap callable arguments}
        (invalid : ¬ CallableValue callable) :
        CallableFaults program context callerEvidence invocationEvidence heap
          callable arguments .notCallable heap
    | builtinArity
        {context callerEvidence invocationEvidence heap function arguments}
        (mismatch : function.id.parameterTypes.length ≠ arguments.length) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.builtin function) arguments
          (.argumentArityMismatch function.id.parameterTypes.length
            arguments.length) heap
    | builtinArgumentType
        {context callerEvidence invocationEvidence heap function arguments
          expected actual}
        (arity : function.id.parameterTypes.length = arguments.length)
        (mismatch : ValuesFirstTypeMismatch arguments function.id.parameterTypes
          expected actual) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.builtin function) arguments (.typeMismatch expected actual) heap
    /-- A conversion of a word that is not canonical for its type. -/
    | builtinFaults
        {context callerEvidence invocationEvidence heap function arguments reason}
        (fault : BuiltinFaults function.id arguments reason) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.builtin function) arguments reason heap
    | globalSignatureMissing
        {context callerEvidence invocationEvidence heap function arguments}
        (missing : FunctionSignatureMissing program
          function.instantiation.declaration) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.global function) arguments
          (.missingDeclaration function.instantiation.declaration) heap
    | globalBodyMissing
        {context callerEvidence invocationEvidence heap function arguments}
        (missing : FunctionBodyMissing program function.instantiation.declaration) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.global function) arguments
          (.missingDeclaration function.instantiation.declaration) heap
    | globalArity
        {context callerEvidence invocationEvidence heap function arguments
          bodyInstance}
        (instantiates : FunctionInstantiates program function.instantiation
          bodyInstance)
        (mismatch : bodyInstance.source.inputs.length ≠ arguments.length) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.global function) arguments
          (.argumentArityMismatch bodyInstance.source.inputs.length
            arguments.length) heap
    | globalBody
        {context callerEvidence invocationEvidence before after function arguments
          bodyInstance reason}
        (instantiates : FunctionInstantiates program function.instantiation
          bodyInstance)
        (invocation_eq : invocationEvidence = function.evidence)
        (fault : BodyFaults program bodyInstance invocationEvidence before arguments
          reason after) :
        CallableFaults program context callerEvidence invocationEvidence before
          (.global function) arguments reason after
    | closureArity
        {context callerEvidence invocationEvidence heap function arguments}
        (mismatch : function.parameters.length ≠ arguments.length) :
        CallableFaults program context callerEvidence invocationEvidence heap
          (.closure function) arguments
          (.argumentArityMismatch function.parameters.length arguments.length) heap
    | closureBody
        {context callerEvidence invocationEvidence before copied bound after function
          arguments entry environment parameterTypes callContext finalContext reason}
        (invocation_eq : invocationEvidence = function.evidence)
        (frame : ClosureFrame program function)
        (parameters_extend : MonoBindersExtend function.source.owner
          function.context function.parameters parameterTypes callContext)
        (copy : EnvironmentCopies function.source function.captured before entry copied)
        (allocate : BindersAllocate entry copied function.parameters
          arguments environment bound)
        (fault : FunctionStatementsFault program callContext function.evidence
          function.source environment bound function.body finalContext reason after) :
        CallableFaults program context callerEvidence invocationEvidence before
          (.closure function) arguments reason after
    | closureControlEscape
        {context callerEvidence invocationEvidence before copied bound after function
          arguments entry environment parameterTypes callContext finalContext outcome}
        (invocation_eq : invocationEvidence = function.evidence)
        (frame : ClosureFrame program function)
        (parameters_extend : MonoBindersExtend function.source.owner
          function.context function.parameters parameterTypes callContext)
        (copy : EnvironmentCopies function.source function.captured before entry copied)
        (allocate : BindersAllocate entry copied function.parameters
          arguments environment bound)
        (execute : FunctionStatementsExecute program callContext function.evidence
          function.source environment bound function.body finalContext outcome after)
        (escaped : (∃ escapedEnvironment, outcome = .breaking escapedEnvironment) ∨
          (∃ escapedEnvironment, outcome = .continuing escapedEnvironment)) :
        CallableFaults program context callerEvidence invocationEvidence before
          (.closure function) arguments .controlEscapedFunction after

  /-- Fault while invoking an instantiated catalog body. -/
  inductive BodyFaults (program : Program) :
      BodyInstance → EvidenceEnvironment → Heap → List Value →
        SemanticFault → Heap → Prop where
    | arity
        {bodyInstance evidence heap arguments}
        (mismatch : bodyInstance.source.inputs.length ≠ arguments.length) :
        BodyFaults program bodyInstance evidence heap arguments
          (.argumentArityMismatch bodyInstance.source.inputs.length
            arguments.length) heap
    | statements
        {bodyInstance evidence before bound after arguments environment roots
          inputTypes lexicalContext finalContext reason}
        (roots_eq : StatementRoots bodyInstance.source.roots roots)
        (inputs_extend : MonoBindersExtend bodyInstance.source.owner
          bodyInstance.context bodyInstance.source.inputs inputTypes lexicalContext)
        (allocate : BindersAllocate [] before bodyInstance.source.inputs arguments
          environment bound)
        (fault : FunctionStatementsFault program lexicalContext evidence
          bodyInstance.source environment bound roots finalContext reason after) :
        BodyFaults program bodyInstance evidence before arguments reason after
    | controlEscape
        {bodyInstance evidence before bound after arguments environment roots outcome
          inputTypes lexicalContext finalContext}
        (roots_eq : StatementRoots bodyInstance.source.roots roots)
        (inputs_extend : MonoBindersExtend bodyInstance.source.owner
          bodyInstance.context bodyInstance.source.inputs inputTypes lexicalContext)
        (allocate : BindersAllocate [] before bodyInstance.source.inputs arguments
          environment bound)
        (execute : FunctionStatementsExecute program lexicalContext evidence
          bodyInstance.source environment bound roots finalContext outcome after)
        (escaped : (∃ escapedEnvironment, outcome = .breaking escapedEnvironment) ∨
          (∃ escapedEnvironment, outcome = .continuing escapedEnvironment)) :
        BodyFaults program bodyInstance evidence before arguments
          .controlEscapedFunction after

  /-- Fault while executing one statement occurrence.  A generalized local
  whose initializer is not a canonical direct lambda reports an explicit
  unsupported-runtime fault before that initializer is evaluated;
  initializer faults therefore propagate only for monomorphic locals. -/
  inductive StatementFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → StatementId → SemanticFault → Heap → Prop where
    | missing
        {context evidence source environment heap id}
        (absent : StatementMissing source id) :
        StatementFaults program context evidence source environment heap id
          (.missingStatement id) heap
    | polymorphicLet
        {context evidence source environment heap id node binder initializer}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .letDecl binder initializer)
        (polymorphic : binder.scheme.quantified ≠ [])
        (unsupported : GeneralizedInitializerUnsupported source binder
          initializer) :
        StatementFaults program context evidence source environment heap id
          (.unsupportedPolymorphicBinder binder.id) heap
    | letInitializer
        {context evidence source environment before after id node binder initializer
          reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .letDecl binder (some initializer))
        (monomorphic : binder.scheme.quantified = [])
        (fault : ExpressionFaults program context evidence source environment
          before initializer reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | returnValue
        {context evidence source environment before after id node expression reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .returnStmt (some expression))
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | expression
        {context evidence source environment before after id node expression
          semicolon reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .expression expression semicolon)
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | assignValue
        {context evidence source environment before after id node assignment
          operator rhs reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .assignValue assignment operator rhs)
        (fault : SourcePlaceAssignmentFaults program context evidence source
          environment before assignment.target operator rhs reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | assignBitNot
        {context evidence source environment before after id node assignment reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .assignBitNot assignment)
        (fault : SourcePlaceBitNotFaults program context evidence source environment
          before assignment.target reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | ifCondition
        {context evidence source environment before after id node condition thenBody
          elseBody reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody elseBody)
        (fault : ExpressionFaults program context evidence source environment
          before condition reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | ifConditionType
        {context evidence source environment before after id node condition thenBody
          elseBody value actual}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody elseBody)
        (evaluate : ExpressionEvaluates program context evidence source environment
          before condition value after)
        (not_boolean : ¬ BooleanValue value)
        (actual_type : ValueRuntimeType value actual) :
        StatementFaults program context evidence source environment before id
          (.typeMismatch .bool actual) after
    | ifTrueBody
        {context evidence source environment before middle after id node condition
          thenBody elseBody finalContext reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody elseBody)
        (evaluate : ExpressionEvaluates program context evidence source environment
          before condition (.bool true) middle)
        (fault : StatementsFault program context evidence source environment middle
          thenBody finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | ifFalseBody
        {context evidence source environment before middle after id node condition
          thenBody body finalContext reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody (some body))
        (evaluate : ExpressionEvaluates program context evidence source environment
          before condition (.bool false) middle)
        (fault : StatementsFault program context evidence source environment middle
          body finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | block
        {context evidence source environment before after id node body finalContext
          reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .block body)
        (fault : StatementsFault program context evidence source environment before
          body finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | matchScrutinee
        {context evidence source environment before after id node resolution reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (fault : ExpressionFaults program context evidence source environment
          before resolution.scrutinee reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | matchPattern
        {context evidence source environment before scrutineeHeap hiddenHeap id node
          resolution scrutinee scrutineeNode location}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (fault : MatchCasesPatternFault context scrutinee resolution.cases) :
        StatementFaults program context evidence source environment before id
          .invalidPattern hiddenHeap
    | matchArmBody
        {context evidence source environment before scrutineeHeap hiddenHeap after id
          node resolution scrutinee scrutineeNode location armBody bindings binders
          values armContext armEnvironment bound finalContext reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (select : MatchCasesSelect context scrutinee resolution.cases
          resolution.defaultBody (.arm armBody bindings))
        (binders_eq : binders = bindings.map Prod.fst)
        (values_eq : values = bindings.map Prod.snd)
        (binders_extend : BindersExtend source.owner context binders armContext)
        (allocate_bindings : BindersAllocate environment hiddenHeap binders values
          armEnvironment bound)
        (fault : StatementsFault program armContext evidence source armEnvironment
          bound armBody finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | matchDefaultBody
        {context evidence source environment before scrutineeHeap hiddenHeap after id
          node resolution scrutinee scrutineeNode location body finalContext reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (select : MatchCasesSelect context scrutinee resolution.cases
          resolution.defaultBody (.default body))
        (fault : StatementsFault program context evidence source environment
          hiddenHeap body finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | forInitializer
        {context evidence source environment before after id node initializer
          condition post body finalContext reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .forLoop initializer condition post body)
        (fault : ForItemsFault program context evidence source environment before
          initializer finalContext reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | forIteration
        {context evidence source environment before initialized after id node
          initializer condition post body loopContext loopEnvironment reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .forLoop initializer condition post body)
        (initializer_executes : ForItemsExecute program context evidence source
          environment before initializer loopContext loopEnvironment initialized)
        (fault : ForLoopFaults program loopContext evidence source loopEnvironment
          initialized condition post body reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    | whileIteration
        {context evidence source environment before after id node condition body
          reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .whileLoop condition body)
        (fault : WhileFaults program context evidence source environment before
          condition body reason after) :
        StatementFaults program context evidence source environment before id
          reason after
    /-- An assembly block that ends the call frame by `stop`, `return`, `revert`, `invalid`
    or `selfdestruct` (`AssemblyHalts`). The heap has the EVM state the block left and the
    cells the statement began with. -/
    | assemblyHalts
        {context evidence source environment before after id node locals block reason}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .assembly locals block)
        (halts : AssemblyHalts environment before locals block reason after) :
        StatementFaults program context evidence source environment before id
          (.halted reason) after

  /-- First fault in ordinary statement sequencing. -/
  inductive StatementsFault (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List StatementId → Context → SemanticFault → Heap → Prop where
    | head
        {context evidence source environment before after statement statements reason}
        (fault : StatementFaults program context evidence source environment before
          statement reason after) :
        StatementsFault program context evidence source environment before
          (statement :: statements) context reason after
    | tail
        {context middleContext finalContext evidence source environment before
          middle after statement statements nextEnvironment reason}
        (head : StatementExecutes program context evidence source environment before
          statement middleContext (.fallthrough nextEnvironment) middle)
        (fault : StatementsFault program middleContext evidence source
          nextEnvironment middle statements finalContext reason after) :
        StatementsFault program context evidence source environment before
          (statement :: statements) finalContext reason after

  /-- First fault in function sequencing, including a final expression. -/
  inductive FunctionStatementsFault (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List StatementId → Context → SemanticFault → Heap → Prop where
    | singleton
        {context evidence source environment before after statement reason}
        (fault : StatementFaults program context evidence source environment before
          statement reason after) :
        FunctionStatementsFault program context evidence source environment before
          [statement] context reason after
    | tailExpression
        {context evidence source environment before after statement node expression
          reason}
        (contains : ContainsStatement source statement node)
        (form_eq : node.form = .expression expression false)
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        FunctionStatementsFault program context evidence source environment before
          [statement] context reason after
    | head
        {context evidence source environment before after statement next rest reason}
        (fault : StatementFaults program context evidence source environment before
          statement reason after) :
        FunctionStatementsFault program context evidence source environment before
          (statement :: next :: rest) context reason after
    | tail
        {context middleContext finalContext evidence source environment before
          middle after statement next rest nextEnvironment reason}
        (head : StatementExecutes program context evidence source environment before
          statement middleContext (.fallthrough nextEnvironment) middle)
        (fault : FunctionStatementsFault program middleContext evidence source
          nextEnvironment middle (next :: rest) finalContext reason after) :
        FunctionStatementsFault program context evidence source environment before
          (statement :: next :: rest) finalContext reason after

  /-- Fault while evaluating place-index expressions or resolving the root. -/
  inductive SourcePlaceFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        PlaceResolution → SemanticFault → Heap → Prop where
    | unbound
        {context evidence source environment heap place}
        (missing : environment.Unbound place.root) :
        SourcePlaceFaults program context evidence source environment heap place
          (.unboundLocal place.root) heap
    | dangling
        {context evidence source environment heap place location}
        (lookup : Environment.LooksUp environment place.root location)
        (missing : heap.Dangling location) :
        SourcePlaceFaults program context evidence source environment heap place
          (.danglingLocation location) heap
    | projectionExpression
        {context evidence source environment before after place location cell reason}
        (lookup : Environment.LooksUp environment place.root location)
        (read : Heap.Reads before location cell)
        (fault : SourceProjectionsFault program context evidence source environment
          before place.projections reason after) :
        SourcePlaceFaults program context evidence source environment before place
          reason after
    | danglingAfterProjections
        {context evidence source environment before after place location cell
          evaluated}
        (lookup : Environment.LooksUp environment place.root location)
        (read : Heap.Reads before location cell)
        (evaluate : SourceProjectionsEvaluate program context evidence source
          environment before place.projections evaluated after)
        (missing : after.Dangling location) :
        SourcePlaceFaults program context evidence source environment before place
          (.danglingLocation location) after
    | projectionRead
        {context evidence source environment before after place location initialCell
          currentCell evaluated initial reason}
        (lookup : Environment.LooksUp environment place.root location)
        (initial_read : Heap.Reads before location initialCell)
        (evaluate : SourceProjectionsEvaluate program context evidence source
          environment before place.projections evaluated after)
        (current_read : Heap.Reads after location currentCell)
        (initial_value : RootInitialValue currentCell initial)
        (fault : ProjectionsFaults initial evaluated reason) :
        SourcePlaceFaults program context evidence source environment before place
          reason after
    | uninitialized
        {context evidence source environment before after place location initialCell
          currentCell evaluated}
        (lookup : Environment.LooksUp environment place.root location)
        (initial_read : Heap.Reads before location initialCell)
        (evaluate : SourceProjectionsEvaluate program context evidence source
          environment before place.projections evaluated after)
        (current_read : Heap.Reads after location currentCell)
        (empty : currentCell.value = none)
        (not_mapping : ¬ ∃ keyType valueType,
          currentCell.type = .mapping keyType valueType)
        (has_projection : evaluated ≠ []) :
        SourcePlaceFaults program context evidence source environment before place
          (.uninitializedLocation location) after
    /-- An element place's leading faults. -/
    | elementPrefix
        {context evidence source environment before after place leading index reason}
        (projections_eq : place.projections = leading ++ [.element index])
        (fault : SourcePlaceFaults program context evidence source environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          reason after) :
        SourcePlaceFaults program context evidence source environment before place
          reason after
    /-- An element place's index faults, once its leading holds a value: a leading not
    yet initialized faults before the index (`elementUninitialized`). -/
    | elementIndex
        {context evidence source environment before middle after place leading index
          prefixTarget reason}
        (projections_eq : place.projections = leading ++ [.element index])
        (prefix_resolves : SourcePlaceResolves program context evidence source
          environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          prefixTarget middle)
        (prefix_initialized : prefixTarget.selected ≠ none)
        (fault : ExpressionFaults program context evidence source environment middle
          index reason after) :
        SourcePlaceFaults program context evidence source environment before place
          reason after
    /-- An element place's index is not a word, once its leading holds a value. -/
    | elementIndexType
        {context evidence source environment before middle after place leading index
          prefixTarget value actual}
        (projections_eq : place.projections = leading ++ [.element index])
        (prefix_resolves : SourcePlaceResolves program context evidence source
          environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          prefixTarget middle)
        (prefix_initialized : prefixTarget.selected ≠ none)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index value after)
        (not_word : ¬ WordValue value)
        (actual_type : ValueRuntimeType value actual) :
        SourcePlaceFaults program context evidence source environment before place
          (.typeMismatch .word actual) after
    /-- An element place from the array's length on panics with `0x32`, as std's
    `lidx` does, before the right side. -/
    | elementOutOfBounds
        {context evidence source environment before middle after place leading index
          element prefixTarget location position cell elements}
        (projections_eq : place.projections = leading ++ [.element index])
        (prefix_resolves : SourcePlaceResolves program context evidence source
          environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          prefixTarget middle)
        (prefix_selected : prefixTarget.selected = some (.arrayRef element location))
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (read : Heap.Reads after location cell)
        (stored : cell.value = some (.arrayObject element elements))
        (out_of_bounds : elements.length ≤ position.val) :
        SourcePlaceFaults program context evidence source environment before place
          (.panic 0x32) after
    /-- An element place whose leading is a local not yet initialized faults as
    reading that local does, before the index. -/
    | elementUninitialized
        {context evidence source environment before after place leading index prefixTarget}
        (projections_eq : place.projections = leading ++ [.element index])
        (prefix_resolves : SourcePlaceResolves program context evidence source
          environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          prefixTarget after)
        (prefix_empty : prefixTarget.selected = none) :
        SourcePlaceFaults program context evidence source environment before place
          (.uninitializedLocation prefixTarget.location) after

  /-- First fault in left-to-right place projection evaluation. -/
  inductive SourceProjectionsFault (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        List PlaceProjection → SemanticFault → Heap → Prop where
    | indexHead
        {context evidence source environment before after expression projections
          reason}
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        SourceProjectionsFault program context evidence source environment before
          (.index expression :: projections) reason after
    | indexTail
        {context evidence source environment before middle after expression key
          projections reason}
        (head : ExpressionEvaluates program context evidence source environment
          before expression key middle)
        (fault : SourceProjectionsFault program context evidence source environment
          middle projections reason after) :
        SourceProjectionsFault program context evidence source environment before
          (.index expression :: projections) reason after
    | memberTail
        {context evidence source environment before after name index projections
          reason}
        (fault : SourceProjectionsFault program context evidence source environment
          before projections reason after) :
        SourceProjectionsFault program context evidence source environment before
          (.member name index :: projections) reason after

  /-- Fault in target-before-RHS assignment, preserving prefix effects. -/
  inductive SourcePlaceAssignmentFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        PlaceResolution → Syntax.ValueAssignOp → ExpressionId → SemanticFault →
        Heap → Prop where
    | target
        {context evidence source environment before after place operator rhs reason}
        (fault : SourcePlaceFaults program context evidence source environment
          before place reason after) :
        SourcePlaceAssignmentFaults program context evidence source environment
          before place operator rhs reason after
    | rhs
        {context evidence source environment before targetHeap after place operator
          rhs target reason}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target targetHeap)
        (fault : ExpressionFaults program context evidence source environment
          targetHeap rhs reason after) :
        SourcePlaceAssignmentFaults program context evidence source environment
          before place operator rhs reason after
    /-- Operand validation occurs only after traversing the latest root. -/
    | operands
        {context evidence source environment before targetHeap rhsHeap place operator
          rhs target right currentCell initial currentSelected}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target targetHeap)
        (evaluate : ExpressionEvaluates program context evidence source environment
          targetHeap rhs right rhsHeap)
        (current_read : Heap.Reads rhsHeap target.location currentCell)
        (root_type_eq : currentCell.type = target.rootType)
        (initial_value : RootInitialValue currentCell initial)
        (path_read : ProjectionsRead initial target.projections currentSelected)
        (invalid : AssignmentOperandsInvalid operator target.selected right) :
        SourcePlaceAssignmentFaults program context evidence source environment
          before place operator rhs (.invalidAssignmentOperands operator) rhsHeap
    /-- A compound operation that panics, after the latest root is traversed. -/
    | panic
        {context evidence source environment before targetHeap rhsHeap place operator
          rhs target right currentCell initial currentSelected code}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target targetHeap)
        (evaluate : ExpressionEvaluates program context evidence source environment
          targetHeap rhs right rhsHeap)
        (current_read : Heap.Reads rhsHeap target.location currentCell)
        (root_type_eq : currentCell.type = target.rootType)
        (initial_value : RootInitialValue currentCell initial)
        (path_read : ProjectionsRead initial target.projections currentSelected)
        (panics : AssignmentOperandsPanic target.valueType operator target.selected right code) :
        SourcePlaceAssignmentFaults program context evidence source environment
          before place operator rhs (.panic code) rhsHeap

    /-- Structural traversal precedes the leaf modifier, so this fault wins
    even if the old snapshot would make a compound operation fail. -/
    | structuralUpdate
        {context evidence source environment before targetHeap rhsHeap place operator
          rhs target right currentCell initial reason}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target targetHeap)
        (evaluate : ExpressionEvaluates program context evidence source environment
          targetHeap rhs right rhsHeap)
        (current_read : Heap.Reads rhsHeap target.location currentCell)
        (root_type_eq : currentCell.type = target.rootType)
        (initial_value : RootInitialValue currentCell initial)
        (fault : ProjectionsFaults initial target.projections reason) :
        SourcePlaceAssignmentFaults program context evidence source environment
          before place operator rhs reason rhsHeap

  /-- Fault in snapshot-only bit-not assignment. -/
  inductive SourcePlaceBitNotFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        PlaceResolution → SemanticFault → Heap → Prop where
    | target
        {context evidence source environment before after place reason}
        (fault : SourcePlaceFaults program context evidence source environment
          before place reason after) :
        SourcePlaceBitNotFaults program context evidence source environment before
          place reason after
    | uninitialized
        {context evidence source environment before after place target}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target after)
        (empty : target.selected = none) :
        SourcePlaceBitNotFaults program context evidence source environment before
          place (.invalidUnaryOperand .bitNot) after
    | operand
        {context evidence source environment before after place target value}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target after)
        (selected : target.selected = some value)
        (invalid : UnaryPrimitiveOperandInvalid .bitNot value) :
        SourcePlaceBitNotFaults program context evidence source environment before
          place (.invalidUnaryOperand .bitNot) after

  /-- Fault in one canonical `for` header item, including the explicit
  boundary for unsupported generalized initializer shapes. -/
  inductive ForItemFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        ForItemForm → SemanticFault → Heap → Prop where
    | polymorphicLet
        {context evidence source environment heap binder initializer}
        (polymorphic : binder.scheme.quantified ≠ [])
        (unsupported : GeneralizedInitializerUnsupported source binder
          initializer) :
        ForItemFaults program context evidence source environment heap
          (.letDecl binder initializer)
          (.unsupportedPolymorphicBinder binder.id) heap
    | letInitializer
        {context evidence source environment before after binder initializer reason}
        (monomorphic : binder.scheme.quantified = [])
        (fault : ExpressionFaults program context evidence source environment
          before initializer reason after) :
        ForItemFaults program context evidence source environment before
          (.letDecl binder (some initializer)) reason after
    | expression
        {context evidence source environment before after expression reason}
        (fault : ExpressionFaults program context evidence source environment
          before expression reason after) :
        ForItemFaults program context evidence source environment before
          (.expression expression) reason after
    | assignValue
        {context evidence source environment before after assignment operator rhs
          reason}
        (fault : SourcePlaceAssignmentFaults program context evidence source
          environment before assignment.target operator rhs reason after) :
        ForItemFaults program context evidence source environment before
          (.assignValue assignment operator rhs) reason after
    | assignBitNot
        {context evidence source environment before after assignment reason}
        (fault : SourcePlaceBitNotFaults program context evidence source environment
          before assignment.target reason after) :
        ForItemFaults program context evidence source environment before
          (.assignBitNot assignment) reason after

  /-- First fault in a canonical `for` header vector. -/
  inductive ForItemsFault (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        List ForItemForm → Context → SemanticFault → Heap → Prop where
    | head
        {context evidence source environment before after item items reason}
        (fault : ForItemFaults program context evidence source environment before
          item reason after) :
        ForItemsFault program context evidence source environment before
          (item :: items) context reason after
    | tail
        {context middleContext finalContext evidence source environment before
          middle after item items nextEnvironment reason}
        (head : ForItemExecutes program context evidence source environment before
          item middleContext nextEnvironment middle)
        (fault : ForItemsFault program middleContext evidence source nextEnvironment
          middle items finalContext reason after) :
        ForItemsFault program context evidence source environment before
          (item :: items) finalContext reason after

  /-- Fault during fuel-free while iteration. -/
  inductive WhileFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        ExpressionId → List StatementId → SemanticFault → Heap → Prop where
    | condition
        {context evidence source environment before after condition body reason}
        (fault : ExpressionFaults program context evidence source environment
          before condition reason after) :
        WhileFaults program context evidence source environment before condition
          body reason after
    | conditionType
        {context evidence source environment before after condition body value actual}
        (evaluate : ExpressionEvaluates program context evidence source environment
          before condition value after)
        (not_boolean : ¬ BooleanValue value)
        (actual_type : ValueRuntimeType value actual) :
        WhileFaults program context evidence source environment before condition
          body (.typeMismatch .bool actual) after
    | body
        {context evidence source environment before conditionHeap after condition
          body finalContext reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (fault : StatementsFault program context evidence source environment
          conditionHeap body finalContext reason after) :
        WhileFaults program context evidence source environment before condition
          body reason after
    | nextFallthrough
        {context evidence source environment before conditionHeap bodyHeap after
          condition body bodyFinalContext bodyEnvironment reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.fallthrough bodyEnvironment) bodyHeap)
        (fault : WhileFaults program context evidence source environment bodyHeap
          condition body reason after) :
        WhileFaults program context evidence source environment before condition
          body reason after
    | nextContinue
        {context evidence source environment before conditionHeap bodyHeap after
          condition body bodyFinalContext bodyEnvironment reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.continuing bodyEnvironment) bodyHeap)
        (fault : WhileFaults program context evidence source environment bodyHeap
          condition body reason after) :
        WhileFaults program context evidence source environment before condition
          body reason after

  /-- Fault during the iterative portion of a canonical `for` loop. -/
  inductive ForLoopFaults (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        ExpressionId → List ForItemForm → List StatementId → SemanticFault →
        Heap → Prop where
    | condition
        {context evidence source environment before after condition post body reason}
        (fault : ExpressionFaults program context evidence source environment
          before condition reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after
    | conditionType
        {context evidence source environment before after condition post body value
          actual}
        (evaluate : ExpressionEvaluates program context evidence source environment
          before condition value after)
        (not_boolean : ¬ BooleanValue value)
        (actual_type : ValueRuntimeType value actual) :
        ForLoopFaults program context evidence source environment before condition
          post body (.typeMismatch .bool actual) after
    | body
        {context evidence source environment before conditionHeap after condition
          post body finalContext reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (fault : StatementsFault program context evidence source environment
          conditionHeap body finalContext reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after
    | postFallthrough
        {context evidence source environment before conditionHeap bodyHeap after
          condition post body bodyFinalContext bodyEnvironment finalContext reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.fallthrough bodyEnvironment) bodyHeap)
        (fault : ForItemsFault program context evidence source environment bodyHeap
          post finalContext reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after
    | postContinue
        {context evidence source environment before conditionHeap bodyHeap after
          condition post body bodyFinalContext bodyEnvironment finalContext reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.continuing bodyEnvironment) bodyHeap)
        (fault : ForItemsFault program context evidence source environment bodyHeap
          post finalContext reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after
    | nextFallthrough
        {context evidence source environment before conditionHeap bodyHeap postHeap
          after condition post body bodyFinalContext postFinalContext bodyEnvironment
          postEnvironment reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.fallthrough bodyEnvironment) bodyHeap)
        (post_executes : ForItemsExecute program context evidence source environment
          bodyHeap post postFinalContext postEnvironment postHeap)
        (fault : ForLoopFaults program context evidence source environment postHeap
          condition post body reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after
    | nextContinue
        {context evidence source environment before conditionHeap bodyHeap postHeap
          after condition post body bodyFinalContext postFinalContext bodyEnvironment
          postEnvironment reason}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.continuing bodyEnvironment) bodyHeap)
        (post_executes : ForItemsExecute program context evidence source environment
          bodyHeap post postFinalContext postEnvironment postHeap)
        (fault : ForLoopFaults program context evidence source environment postHeap
          condition post body reason after) :
        ForLoopFaults program context evidence source environment before condition
          post body reason after

end

/-! ## Public outcome closures -/

/-- After the base and key results agree, neither successful mapping-read rule
can meet the runtime mismatch premise of `indexKeyType`. -/
theorem ExpressionFormEvaluates.index_excludes_keyType
    {p c d s env h base index ids path v k keyType valueType entries middle key actual}
    (success : ExpressionFormEvaluates p c d s env h (.index base index) ids path v k)
    (base_agrees : ∀ {b m}, ExpressionEvaluates p c d s env h base b m →
      .mapping keyType valueType entries = b ∧ middle = m)
    (key_agrees : ∀ {x t}, ExpressionEvaluates p c d s env middle index x t → key = x)
    (typed : ValueRuntimeType key actual) (mismatch : runtimeType actual ≠ runtimeType keyType) : False := by
  cases success with
  | indexFound _ b i guard _ | indexDefault _ b i guard _ _ =>
    obtain ⟨eq, rfl⟩ := base_agrees b
    cases eq
    cases key_agrees i
    exact mismatch (guard.agrees typed)

/-- A successful direct form excludes the signature-fault constructor with
any argument result, terminal heap, or structural cut of this occurrence. -/
theorem ExpressionFormEvaluates.direct_excludes_requirements
    {p c d s env h callee args inst ids path v k signature failed}
    (success : ExpressionFormEvaluates p c d s env h (.call callee args (.declaration inst)) ids path v k)
    (unique : RequirementIdsUnique c) (layout : DirectCallSignatureLayout ids path signature)
    (fault : RequirementsFault c d signature inst.predicates failed) : False := by
  cases success with
  | directCall _ _ _ _ _ _ produced _ => exact produced.excludes_signature_fault unique layout fault

/-- The disjoint tagged closure of successful and faulting expression steps. -/
inductive ExpressionEvaluatesOutcome (program : Program) :
    Context → EvidenceEnvironment → TypedSource → Environment → Heap →
      ExpressionId → ExpressionOutcome → Heap → Prop where
  | value
      {context evidence source environment before after id result}
      (evaluates : ExpressionEvaluates program context evidence source environment
        before id result after) :
      ExpressionEvaluatesOutcome program context evidence source environment before
        id (.value result) after
  | fault
      {context evidence source environment before after id reason}
      (faults : ExpressionFaults program context evidence source environment before
        id reason after) :
      ExpressionEvaluatesOutcome program context evidence source environment before
        id (.fault reason) after

/-- At the Core-representable residualization boundary, a successful
mathematical source value must additionally be materializable. Keeping this
phase explicit prevents rejection here from being confused with a fault in
ordinary source evaluation. -/
inductive RuntimeExpressionEvaluatesOutcome (program : Program) :
    Context → EvidenceEnvironment → TypedSource → Environment → Heap →
      ExpressionId → ExpressionOutcome → Heap → Prop where
  | value
      {context evidence source environment before after id result}
      (evaluates : ExpressionEvaluates program context evidence source environment
        before id result after)
      (accepted : RuntimeBoundaryAccepts result) :
      RuntimeExpressionEvaluatesOutcome program context evidence source environment
        before id (.value result) after
  | semanticFault
      {context evidence source environment before after id reason}
      (faults : ExpressionFaults program context evidence source environment before
        id reason after) :
      RuntimeExpressionEvaluatesOutcome program context evidence source environment
        before id (.fault reason) after
  | stagingViolation
      {context evidence source environment before after id result}
      (evaluates : ExpressionEvaluates program context evidence source environment
        before id result after)
      (rejected : RuntimeBoundaryRejects result) :
      RuntimeExpressionEvaluatesOutcome program context evidence source environment
        before id (.fault .stagingViolation) after

/-- One statement either follows the existing control semantics or faults. -/
inductive StatementExecutesOutcome (program : Program) :
    Context → EvidenceEnvironment → TypedSource → Environment → Heap →
      StatementId → Context → ControlOutcome → Heap → Prop where
  | control
      {context finalContext evidence source environment before after id outcome}
      (executes : StatementExecutes program context evidence source environment
        before id finalContext outcome after) :
      StatementExecutesOutcome program context evidence source environment before id
        finalContext outcome after
  | fault
      {context evidence source environment before after id reason}
      (faults : StatementFaults program context evidence source environment before
        id reason after) :
      StatementExecutesOutcome program context evidence source environment before id
        context (.fault reason) after

/-- A statement sequence exposes `ControlOutcome.fault` at the exact prefix. -/
inductive StatementsExecuteOutcome (program : Program) :
    Context → EvidenceEnvironment → TypedSource → Environment → Heap →
      List StatementId → Context → ControlOutcome → Heap → Prop where
  | control
      {context finalContext evidence source environment before after statements
        outcome}
      (executes : StatementsExecute program context evidence source environment
        before statements finalContext outcome after) :
      StatementsExecuteOutcome program context evidence source environment before
        statements finalContext outcome after
  | fault
      {context finalContext evidence source environment before after statements
        reason}
      (faults : StatementsFault program context evidence source environment before
        statements finalContext reason after) :
      StatementsExecuteOutcome program context evidence source environment before
        statements finalContext (.fault reason) after

/-- Function sequencing similarly reifies fault control. -/
inductive FunctionStatementsExecuteOutcome (program : Program) :
    Context → EvidenceEnvironment → TypedSource → Environment → Heap →
      List StatementId → Context → ControlOutcome → Heap → Prop where
  | control
      {context finalContext evidence source environment before after statements
        outcome}
      (executes : FunctionStatementsExecute program context evidence source
        environment before statements finalContext outcome after) :
      FunctionStatementsExecuteOutcome program context evidence source environment
        before statements finalContext outcome after
  | fault
      {context finalContext evidence source environment before after statements
        reason}
      (faults : FunctionStatementsFault program context evidence source environment
        before statements finalContext reason after) :
      FunctionStatementsExecuteOutcome program context evidence source environment
        before statements finalContext (.fault reason) after

namespace ExpressionEvaluatesOutcome

theorem contains_or_missing
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment} {before after : Heap}
    {id : ExpressionId} {outcome : ExpressionOutcome}
    (evaluation : ExpressionEvaluatesOutcome program context evidence source
      environment before id outcome after) :
    (∃ node, ContainsExpression source id node) ∨ ExpressionMissing source id := by
  cases evaluation with
  | value evaluates => exact .inl evaluates.contains
  | fault faults =>
      cases faults with
      | missing absent => exact .inr absent
      | form contains _ => exact .inl ⟨_, contains⟩
      | coercion contains _ _ => exact .inl ⟨_, contains⟩
      | generalizedLocalRequirement contains _ _ _ _ _ _ _ _ =>
          exact .inl ⟨_, contains⟩
      | generalizedLocalCoercion contains _ _ _ _ _ _ _ _ =>
          exact .inl ⟨_, contains⟩

end ExpressionEvaluatesOutcome

/-- With no intervening RHS, a successful place resolution cannot develop a
missing-default path failure. This covers the structural path of bit-not
assignment, whose write uses the same post-index heap. -/
theorem SourcePlaceResolves.excludes_projection_fault
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment}
    {before after : Heap} {place : PlaceResolution} {target : ResolvedPlace}
    (resolved : SourcePlaceResolves program context evidence source environment
      before place target after)
    {currentCell : Cell} {initial : Option Value} {reason : SemanticFault}
    (current_read : Heap.Reads after target.location currentCell)
    (initial_value : RootInitialValue currentCell initial) :
    ¬ ProjectionsFaults initial target.projections reason := by
  cases resolved with
  | intro _ _ _ read rootValue selected =>
      have sameCell := read.functional current_read
      cases sameCell
      have sameInitial := rootValue.functional initial_value
      cases sameInitial
      intro fault
      exact fault.excludes_read selected
  | element _ _ _ _ _ _ _ =>
      intro fault
      cases fault

end Solcore.SourceSemantics.Dynamic
