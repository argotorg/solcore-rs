import Solcore.SourceSemantics.WellFormed
import Solcore.SourceSemantics.Ownership
import Solcore.SourceSemantics.Instantiation
import Solcore.SourceSemantics.Binders
import Solcore.Frontend.SourceInference.Internal.TypedIRProperties

/-!
# Closure of the occurrence graph

Reachability and scoping over the occurrence graph. Main declarations: `Reachable`,
`OccurrenceGraphClosed`, `OccurrenceGraphAcyclic`, `TemplateScopeCovered`.
-/

/-!
Reachability and acyclicity of resolved source occurrence graphs.

The base closure judgment proves that every retained edge names a node.  This
module additionally excludes unreachable table entries and cyclic occurrence
spines, independently of the executable lookup functions.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend.SourceInference

/-- Extending the node table by a suffix preserves an exact heterogeneous
node occurrence.  No owner or root premise is needed because `ContainsNode`
is deliberately just typed table membership. -/
theorem ContainsNode.of_nodes_prefix
    {before after : TypedSource} {id : NodeId} {node : Node}
    (nodesPrefix : before.nodes <+: after.nodes)
    (contains : ContainsNode before id node) :
    ContainsNode after id node := by
  exact ⟨nodesPrefix.subset contains.1, contains.2⟩

/-- Extending the node table by a suffix preserves an exact expression
occurrence. -/
theorem ContainsExpression.of_nodes_prefix
    {before after : TypedSource} {id : ExpressionId} {node : ExpressionNode}
    (nodesPrefix : before.nodes <+: after.nodes)
    (contains : ContainsExpression before id node) :
    ContainsExpression after id node := by
  exact ⟨nodesPrefix.subset contains.1, contains.2⟩

/-- Extending the node table by a suffix preserves an exact statement
occurrence. -/
theorem ContainsStatement.of_nodes_prefix
    {before after : TypedSource} {id : StatementId} {node : StatementNode}
    (nodesPrefix : before.nodes <+: after.nodes)
    (contains : ContainsStatement before id node) :
    ContainsStatement after id node := by
  exact ⟨nodesPrefix.subset contains.1, contains.2⟩

/-- One direct, category-preserving occurrence edge. -/
def DirectChild (source : TypedSource) (parent child : NodeId) : Prop :=
  ∃ node, ContainsNode source parent node ∧ child ∈ nodeChildIds node

private theorem initializedLetBinding_initializer_mem_forItemChildIds
    {item : ForItemForm} {binding : InitializedLetBinding}
    (member : binding ∈ forItemInitializedLetBindings item) :
    binding.initializer ∈ forItemChildIds item := by
  cases item with
  | letDecl binder initializer =>
      cases initializer with
      | none => simp [forItemInitializedLetBindings] at member
      | some initializer =>
          have bindingEq : binding = {
              binder := binder
              initializer := .expression initializer
            } := by
            simpa [forItemInitializedLetBindings] using member
          subst binding
          simp [forItemChildIds, ForItemForm.references]
  | expression _ => simp [forItemInitializedLetBindings] at member
  | assignValue _ _ _ => simp [forItemInitializedLetBindings] at member
  | assignBitNot _ => simp [forItemInitializedLetBindings] at member

private theorem initializedLetBinding_initializer_mem_forItemsChildIds
    {items : List ForItemForm} {binding : InitializedLetBinding}
    (member : binding ∈ items.flatMap forItemInitializedLetBindings) :
    binding.initializer ∈ items.flatMap forItemChildIds := by
  rcases List.mem_flatMap.mp member with ⟨item, itemMem, bindingMem⟩
  exact List.mem_flatMap.mpr ⟨item, itemMem,
    initializedLetBinding_initializer_mem_forItemChildIds bindingMem⟩

private theorem initializedLetBinding_initializer_mem_statementChildIds
    {form : StatementForm} {binding : InitializedLetBinding}
    (member : binding ∈ statementInitializedLetBindings form) :
    binding.initializer ∈ statementChildIds form := by
  cases form with
  | letDecl binder initializer =>
      cases initializer with
      | none => simp [statementInitializedLetBindings] at member
      | some initializer =>
          have bindingEq : binding = {
              binder := binder
              initializer := .expression initializer
            } := by
            simpa [statementInitializedLetBindings] using member
          subst binding
          simp [statementChildIds, StatementForm.references]
  | forLoop initializer condition post body =>
      simp only [statementInitializedLetBindings] at member
      rcases List.mem_append.mp member with initializerMem | postMem
      · have childMem :=
          initializedLetBinding_initializer_mem_forItemsChildIds initializerMem
        have childMem' : binding.initializer ∈
            initializer.flatMap ForItemForm.references := by
          simpa [forItemChildIds] using childMem
        simp only [statementChildIds, StatementForm.references,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inl (Or.inl childMem'))
      · have childMem :=
          initializedLetBinding_initializer_mem_forItemsChildIds postMem
        have childMem' : binding.initializer ∈
            post.flatMap ForItemForm.references := by
          simpa [forItemChildIds] using childMem
        simp only [statementChildIds, StatementForm.references,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inr childMem')
  | returnStmt _ => simp [statementInitializedLetBindings] at member
  | expression _ _ => simp [statementInitializedLetBindings] at member
  | assignValue _ _ _ => simp [statementInitializedLetBindings] at member
  | assignBitNot _ => simp [statementInitializedLetBindings] at member
  | ifThen _ _ _ => simp [statementInitializedLetBindings] at member
  | block _ => simp [statementInitializedLetBindings] at member
  | matchWith _ => simp [statementInitializedLetBindings] at member
  | whileLoop _ _ => simp [statementInitializedLetBindings] at member
  | breakStmt => simp [statementInitializedLetBindings] at member
  | continueStmt => simp [statementInitializedLetBindings] at member
  | assembly => simp [statementInitializedLetBindings] at member

namespace InitializedLetBinding

/-- Recover the exact statement table node which owns an initialized local
binding, rather than just its occurrence identity. -/
theorem owningStatement
    {source : TypedSource} {binding : InitializedLetBinding}
    (member : binding ∈ initializedLetBindings source) :
    ∃ node : StatementNode,
      ContainsStatement source node.id node ∧
      binding ∈ statementInitializedLetBindings node.form ∧
      DirectChild source (.statement node.id) binding.initializer := by
  unfold initializedLetBindings at member
  rcases List.mem_flatMap.mp member with ⟨node, nodeMem, bindingMem⟩
  cases node with
  | expression _ => simp at bindingMem
  | statement node =>
      refine ⟨node, ⟨nodeMem, rfl⟩, bindingMem,
        .statement node, ⟨nodeMem, rfl⟩, ?_⟩
      exact initializedLetBinding_initializer_mem_statementChildIds bindingMem

/-- Every retained initialized binding contributes its initializer as a
direct child of the statement occurrence which owns the binding. -/
theorem directStatementChild
    {source : TypedSource} {binding : InitializedLetBinding}
    (member : binding ∈ initializedLetBindings source) :
    ∃ parent : StatementId,
      DirectChild source (.statement parent) binding.initializer := by
  unfold initializedLetBindings at member
  rcases List.mem_flatMap.mp member with ⟨node, nodeMem, bindingMem⟩
  cases node with
  | expression _ => simp at bindingMem
  | statement node =>
      refine ⟨node.id, .statement node, ⟨nodeMem, rfl⟩, ?_⟩
      exact initializedLetBinding_initializer_mem_statementChildIds bindingMem

/-- Category-erased form of `directStatementChild`. -/
theorem directChild
    {source : TypedSource} {binding : InitializedLetBinding}
    (member : binding ∈ initializedLetBindings source) :
    ∃ parent, DirectChild source parent binding.initializer := by
  rcases directStatementChild member with ⟨parent, edge⟩
  exact ⟨.statement parent, edge⟩

end InitializedLetBinding

/-- A nonempty path through direct occurrence edges. -/
inductive Descends (source : TypedSource) : NodeId → NodeId → Prop where
  | direct {parent child : NodeId}
      (edge : DirectChild source parent child) :
      Descends source parent child
  | step {parent middle child : NodeId}
      (edge : DirectChild source parent middle)
      (tail : Descends source middle child) :
      Descends source parent child

/-- Reflexive containment below one occurrence root, defined from the single
proper-descendant relation used by the occurrence graph. -/
def InReflexiveSubtree (source : TypedSource) (root occurrence : NodeId) : Prop :=
  occurrence = root ∨ Descends source root occurrence

/-- One occurrence lies in the initializer subtree of a retained initialized
local binding. -/
def InInitializedLetSubtree (source : TypedSource)
    (binding : InitializedLetBinding) (occurrence : NodeId) : Prop :=
  binding ∈ initializedLetBindings source ∧
    InReflexiveSubtree source binding.initializer occurrence

/-- One occurrence lies in the initializer scope of this exact qualified
template owner. -/
def LocalSchemeTemplateOwner.Scopes (source : TypedSource)
    (owner : LocalSchemeTemplateOwner) (occurrence : NodeId) : Prop :=
  ContainsLocalSchemeTemplate source owner ∧
    InReflexiveSubtree source owner.initializer occurrence

/-- Every qualified local-scheme template whose initializer scope contains an
occurrence is available as an assumption in the occurrence's static context. -/
def TemplateScopeCovered (source : TypedSource) (context : Context)
    (occurrence : NodeId) : Prop :=
  ∀ owner : LocalSchemeTemplateOwner, owner.Scopes source occurrence →
    owner.requirement.predicate ∈ context.assumptions

namespace LocalSchemeTemplateOwner

theorem scopes_initializer
    {source : TypedSource} {owner : LocalSchemeTemplateOwner}
    (contains : ContainsLocalSchemeTemplate source owner) :
    owner.Scopes source owner.initializer :=
  ⟨contains, Or.inl rfl⟩

end LocalSchemeTemplateOwner

/-- A retained template row has a primary requirement occurrence inside the
initializer subtree of the exact local scheme which owns it.  Whole-body
requirement ownership separately makes that primary occurrence unique.  This
strengthens flat template ownership with the lexical fact needed by a scoped
ledger. -/
inductive LocalSchemeTemplateRowScoped (source : TypedSource)
    (row : SolvedRequirement) : Prop where
  | intro
      (owner : LocalSchemeTemplateOwner)
      (contains : ContainsLocalSchemeTemplate source owner)
      (id_eq : row.id = owner.requirement.templateRequirement)
      (predicate_eq : row.predicate = owner.requirement.predicate)
      (evidence_eq : row.evidence = .assumption owner.requirement.predicate)
      (occurrence : NodeId)
      (occurs : PrimaryRequirementOccursAt source occurrence row.id)
      (inScope : owner.Scopes source occurrence) :
      LocalSchemeTemplateRowScoped source row

namespace LocalSchemeTemplateRowScoped

/-- Scoped template use entails the corresponding exact source ownership. -/
theorem owned
    {source : TypedSource} {row : SolvedRequirement}
    (rowScoped : LocalSchemeTemplateRowScoped source row) :
    LocalSchemeTemplateRowOwned source row := by
  cases rowScoped with
  | intro owner contains idEq predicateEq evidenceEq _ _ _ =>
      exact .intro owner contains idEq predicateEq evidenceEq

/-- The identity of a scoped row belongs to the source template inventory. -/
theorem template_id_mem
    {source : TypedSource} {row : SolvedRequirement}
    (rowScoped : LocalSchemeTemplateRowScoped source row) :
    row.id ∈ sourceLocalSchemeTemplateIds source :=
  rowScoped.owned.template_id_mem

/-- A scoped row has a primary source attachment. -/
theorem primary_occurrence
    {source : TypedSource} {row : SolvedRequirement}
    (rowScoped : LocalSchemeTemplateRowScoped source row) :
    ∃ occurrence, PrimaryRequirementOccursAt source occurrence row.id := by
  cases rowScoped with
  | intro _ _ _ _ _ occurrence occurs _ => exact ⟨occurrence, occurs⟩

/-- Expose the exact owner and the initializer-local primary occurrence
without reopening the inductive relation at downstream use sites. -/
theorem exact_owner
    {source : TypedSource} {row : SolvedRequirement}
    (rowScoped : LocalSchemeTemplateRowScoped source row) :
    ∃ owner occurrence,
      ContainsLocalSchemeTemplate source owner ∧
      row.id = owner.requirement.templateRequirement ∧
      row.predicate = owner.requirement.predicate ∧
      row.evidence = .assumption owner.requirement.predicate ∧
      PrimaryRequirementOccursAt source occurrence row.id ∧
      owner.Scopes source occurrence := by
  cases rowScoped with
  | intro owner contains idEq predicateEq evidenceEq occurrence occurs inScope =>
      exact ⟨owner, occurrence, contains, idEq, predicateEq, evidenceEq,
        occurs, inScope⟩

end LocalSchemeTemplateRowScoped

/-- An occurrence is reachable from one of the declaration roots. -/
inductive Reachable (source : TypedSource) : NodeId → Prop where
  | root {id : NodeId} (member : id ∈ source.roots) : Reachable source id
  | child {parent child : NodeId}
      (parent_reachable : Reachable source parent)
      (edge : DirectChild source parent child) :
      Reachable source child

/-- Every retained table node contributes to the represented declaration. -/
def AllNodesReachable (source : TypedSource) : Prop :=
  ∀ node, node ∈ source.nodes → Reachable source node.id

/-- No occurrence can be its own proper descendant. -/
def OccurrenceGraphAcyclic (source : TypedSource) : Prop :=
  ∀ id, ¬ Descends source id id

/-- Declaration roots are occurrence positions, rather than a bag of entry
points.  Repeating a root would execute the same occurrence more than once. -/
def RootsUnique (source : TypedSource) : Prop :=
  source.roots.Nodup

/-- A parent may not retain the same child occurrence in two operand slots.
Together with `ChildHasUniqueParent`, this gives every non-root occurrence
exactly one incoming edge once reachability is known. -/
def ChildSlotsUnique (source : TypedSource) : Prop :=
  ∀ node, node ∈ source.nodes → (nodeChildIds node).Nodup

/-- One occurrence cannot be shared by two distinct parents. -/
def ChildHasUniqueParent (source : TypedSource) : Prop :=
  ∀ {left right child},
    DirectChild source left child →
    DirectChild source right child →
    left = right

/-- A declaration root has no incoming edge.  Thus roots and proper children
are disjoint occurrence classes. -/
def RootsHaveNoParent (source : TypedSource) : Prop :=
  ∀ {root parent}, root ∈ source.roots →
    ¬ DirectChild source parent root

/-- Full structural closure required by recursive source judgments. -/
structure OccurrenceGraphClosed (source : TypedSource) : Prop where
  wellFormed : OccurrenceGraphWellFormed source
  rootsUnique : RootsUnique source
  childSlotsUnique : ChildSlotsUnique source
  childHasUniqueParent : ChildHasUniqueParent source
  rootsHaveNoParent : RootsHaveNoParent source
  allNodesReachable : AllNodesReachable source
  acyclic : OccurrenceGraphAcyclic source

namespace Descends

theorem trans
    {source : TypedSource} {first middle last : NodeId}
    (left : Descends source first middle)
    (right : Descends source middle last) :
    Descends source first last := by
  induction left with
  | direct edge => exact .step edge right
  | step edge _ induction => exact .step edge (induction right)

/-- Every nonempty descendant path exposes its final incoming edge together
with the possibly empty prefix leading to that edge's parent. -/
theorem final_edge
    {source : TypedSource} {first last : NodeId}
    (path : Descends source first last) :
    ∃ parent, DirectChild source parent last ∧
      (first = parent ∨ Descends source first parent) := by
  induction path with
  | direct edge =>
      exact ⟨_, edge, Or.inl rfl⟩
  | step edge _ induction =>
      rcases induction with ⟨parent, finalEdge, pathPrefix⟩
      refine ⟨parent, finalEdge, Or.inr ?_⟩
      rcases pathPrefix with middleEq | pathPrefix
      · subst parent
        exact .direct edge
      · exact .step edge pathPrefix

/-- The start of every nonempty descendant path is represented by an exact
node in the source table. -/
theorem start_node
    {source : TypedSource} {first last : NodeId}
    (path : Descends source first last) :
    ∃ node, ContainsNode source first node := by
  cases path with
  | direct edge =>
      rcases edge with ⟨node, contains, _⟩
      exact ⟨node, contains⟩
  | step edge _ =>
      rcases edge with ⟨node, contains, _⟩
      exact ⟨node, contains⟩

end Descends

namespace LocalSchemeTemplateOwner

/-- If a template scope contains a child without starting at that child, its
scope also contains the child's unique parent. -/
theorem scopes_parent_of_scopes_child
    {source : TypedSource} {owner : LocalSchemeTemplateOwner}
    {parent child : NodeId}
    (uniqueParent : ChildHasUniqueParent source)
    (edge : DirectChild source parent child)
    (scopes : owner.Scopes source child)
    (notRoot : owner.initializer ≠ child) :
    owner.Scopes source parent := by
  rcases scopes with ⟨contains, childInScope⟩
  refine ⟨contains, ?_⟩
  rcases childInScope with childEq | path
  · exact False.elim (notRoot childEq.symm)
  · obtain ⟨lastParent, finalEdge, pathPrefix⟩ := path.final_edge
    have lastParentEq : lastParent = parent :=
      uniqueParent finalEdge edge
    subst lastParent
    rcases pathPrefix with initializerEq | pathPrefix
    · exact Or.inl initializerEq.symm
    · exact Or.inr pathPrefix

end LocalSchemeTemplateOwner

namespace TemplateScopeCovered

/-- Declaration roots are outside every qualified initializer scope because a
retained initializer always has an owning statement parent. -/
theorem root
    {source : TypedSource} {context : Context} {root : NodeId}
    (rootsHaveNoParent : RootsHaveNoParent source)
    (member : root ∈ source.roots) :
    TemplateScopeCovered source context root := by
  intro owner scopes
  have impossible : False := by
    rcases scopes with ⟨contains, rootInScope⟩
    rcases rootInScope with rootEq | path
    · obtain ⟨parent, edge⟩ :=
        InitializedLetBinding.directChild (owner.binding_mem contains)
      exact rootsHaveNoParent member (by simpa [rootEq] using edge)
    · obtain ⟨_, finalEdge, _⟩ := path.final_edge
      exact rootsHaveNoParent member finalEdge
  exact impossible.elim

/-- Coverage propagates over a direct child edge.  A template rooted at the
child must be supplied explicitly; every enclosing template is inherited from
the uniquely determined parent and transported by assumption weakening. -/
theorem child
    {source : TypedSource} {parent child : NodeId}
    {parentContext childContext : Context}
    (parentCovered : TemplateScopeCovered source parentContext parent)
    (uniqueParent : ChildHasUniqueParent source)
    (edge : DirectChild source parent child)
    (assumptions_mono :
      parentContext.assumptions ⊆ childContext.assumptions)
    (newRootCovered : ∀ owner : LocalSchemeTemplateOwner,
      ContainsLocalSchemeTemplate source owner →
      owner.initializer = child →
      owner.requirement.predicate ∈ childContext.assumptions) :
    TemplateScopeCovered source childContext child := by
  intro owner scopes
  by_cases isNewRoot : owner.initializer = child
  · exact newRootCovered owner scopes.1 isNewRoot
  · exact assumptions_mono (parentCovered owner
      (owner.scopes_parent_of_scopes_child uniqueParent edge scopes isNewRoot))

/-- A statement with no initialized local binding cannot start a fresh
qualified-template scope at one of its expression children.  Every other
enclosing template assumption is inherited from the parent statement. -/
theorem statementExpressionChild_of_noBindings
    {source : TypedSource} {context : Context}
    {parent : StatementId} {child : ExpressionId}
    {node : StatementNode}
    (parentCovered :
      TemplateScopeCovered source context (.statement parent))
    (closed : OccurrenceGraphClosed source)
    (contains : ContainsStatement source parent node)
    (noBindings : statementInitializedLetBindings node.form = [])
    (edge : DirectChild source (.statement parent) (.expression child)) :
    TemplateScopeCovered source context (.expression child) := by
  apply TemplateScopeCovered.child parentCovered
    closed.childHasUniqueParent edge (fun _ member => member)
  intro owner ownerContains initializerEq
  obtain ⟨ownerNode, ownerContains, bindingMem, ownerEdge⟩ :=
    InitializedLetBinding.owningStatement
      (owner.binding_mem ownerContains)
  have ownerEdge' :
      DirectChild source (.statement ownerNode.id) (.expression child) := by
    simpa [initializerEq] using ownerEdge
  have parentEq : ownerNode.id = parent := by
    have nodesEq := closed.childHasUniqueParent ownerEdge' edge
    cases nodesEq
    rfl
  have nodeEq : ownerNode = node := by
    have ownerLookup := lookupStatement?_complete
      closed.wellFormed.nodeOccurrencesUnique ownerContains
    have parentLookup := lookupStatement?_complete
      closed.wellFormed.nodeOccurrencesUnique contains
    rw [parentEq, parentLookup] at ownerLookup
    exact Option.some.inj ownerLookup.symm
  subst ownerNode
  simp [noBindings] at bindingMem

/-- The same transport in the form in which statement branch inversions
usually expose a child: membership in the node's canonical reference list. -/
theorem statementExpressionChild_of_noBindings_and_reference
    {source : TypedSource} {context : Context}
    {parent : StatementId} {child : ExpressionId}
    {node : StatementNode}
    (parentCovered :
      TemplateScopeCovered source context (.statement parent))
    (closed : OccurrenceGraphClosed source)
    (contains : ContainsStatement source parent node)
    (noBindings : statementInitializedLetBindings node.form = [])
    (member : .expression child ∈ node.form.references) :
    TemplateScopeCovered source context (.expression child) := by
  apply statementExpressionChild_of_noBindings parentCovered closed contains
    noBindings
  refine ⟨.statement node, ?_, ?_⟩
  · change Node.statement node ∈ source.nodes ∧
      (Node.statement node).id = .statement parent
    refine ⟨contains.1, ?_⟩
    simpa [Node.id] using congrArg NodeId.statement contains.2
  · simpa [nodeChildIds, Node.references] using member

/-- The condition slot of a `for` statement is distinct from every
initializer/post-item slot.  Hence it cannot start a qualified local-scheme
initializer scope, even though the enclosing statement contains initialized
header bindings.  The condition inherits the parent's template assumptions. -/
theorem forLoopCondition
    {source : TypedSource} {parentContext conditionContext : Context}
    {id : StatementId} {span : Syntax.SourceSpan} {type : TypeSystem.Ty}
    {initializer post : List ForItemForm} {condition : ExpressionId}
    {body : List StatementId}
    (parentCovered : TemplateScopeCovered source parentContext (.statement id))
    (closed : OccurrenceGraphClosed source)
    (contains : ContainsStatement source id {
      id, span, type, form := .forLoop initializer condition post body })
    (assumptionsEq : conditionContext.assumptions =
      parentContext.assumptions) :
    TemplateScopeCovered source conditionContext (.expression condition) := by
  let node : StatementNode := {
    id, span, type, form := .forLoop initializer condition post body }
  have edge : DirectChild source (.statement id)
      (.expression condition) := by
    refine ⟨.statement node, ⟨contains.1, rfl⟩, ?_⟩
    simp [node, nodeChildIds, Node.references, StatementForm.references]
  apply TemplateScopeCovered.child parentCovered
    closed.childHasUniqueParent edge
  · intro predicate member
    rw [assumptionsEq]
    exact member
  · intro owner ownerContains initializerEq
    obtain ⟨ownerNode, ownerNodeContains, bindingMem, ownerEdge⟩ :=
      InitializedLetBinding.owningStatement
        (owner.binding_mem ownerContains)
    have parentEq : ownerNode.id = id := by
      have equal := closed.childHasUniqueParent
        (by simpa [initializerEq] using ownerEdge) edge
      exact NodeId.statement.inj equal
    have nodeEq : ownerNode = node := by
      have ownerLookup := lookupStatement?_complete
        closed.wellFormed.nodeOccurrencesUnique ownerNodeContains
      have parentLookup := lookupStatement?_complete
        closed.wellFormed.nodeOccurrencesUnique contains
      rw [parentEq, parentLookup] at ownerLookup
      exact Option.some.inj ownerLookup.symm
    subst ownerNode
    have slots : (initializer.flatMap ForItemForm.references ++
        (.expression condition ::
          (post.flatMap ForItemForm.references ++
            body.map NodeId.statement))).Nodup := by
      have unique := closed.childSlotsUnique (.statement node) contains.1
      simpa [node, nodeChildIds, Node.references,
        StatementForm.references, List.append_assoc]
        using unique
    have separated := (List.nodup_append.mp slots).2.2
    have tailUnique := (List.nodup_append.mp slots).2.1
    have notInInitializer : (.expression condition : NodeId) ∉
        initializer.flatMap ForItemForm.references := by
      intro member
      exact separated _ member _ (by simp) rfl
    have notInPost : (.expression condition : NodeId) ∉
        post.flatMap ForItemForm.references := by
      intro member
      have firstFresh := (List.nodup_cons.mp tailUnique).1
      exact firstFresh (List.mem_append.mpr (Or.inl member))
    simp only [node, statementInitializedLetBindings,
      List.mem_append] at bindingMem
    rcases bindingMem with initialized | after
    · have reference :=
        initializedLetBinding_initializer_mem_forItemsChildIds initialized
      rw [initializerEq] at reference
      exact False.elim (notInInitializer (by
        simpa [forItemChildIds] using reference))
    · have reference :=
        initializedLetBinding_initializer_mem_forItemsChildIds after
      rw [initializerEq] at reference
      exact False.elim (notInPost (by
        simpa [forItemChildIds] using reference))

/-- Coverage propagates between expression occurrences in the same context.
An expression child cannot start a local-scheme initializer: every such
initializer already has a statement parent, contradicting unique incoming
parents for the supplied expression edge. -/
theorem expressionChild
    {source : TypedSource} {context : Context}
    {parent child : ExpressionId}
    (parentCovered :
      TemplateScopeCovered source context (.expression parent))
    (closed : OccurrenceGraphClosed source)
    (edge : DirectChild source (.expression parent) (.expression child)) :
    TemplateScopeCovered source context (.expression child) := by
  apply TemplateScopeCovered.child parentCovered closed.childHasUniqueParent
    edge (fun _ member => member)
  intro owner contains initializerEq
  obtain ⟨statement, statementEdge⟩ :=
    InitializedLetBinding.directStatementChild (owner.binding_mem contains)
  have statementEdge' :
      DirectChild source (.statement statement) (.expression child) := by
    simpa [initializerEq] using statementEdge
  have impossible :
      (NodeId.expression parent : NodeId) = .statement statement :=
    closed.childHasUniqueParent edge statementEdge'
  cases impossible

/-- Coverage propagates from an expression occurrence to a direct statement
child while assumptions may grow.  A statement child cannot start a
local-scheme initializer: every retained initializer already has a statement
parent, contradicting unique incoming parents for the supplied expression
edge. -/
theorem expressionStatementChild
    {source : TypedSource} {parentContext childContext : Context}
    {parent : ExpressionId} {child : StatementId}
    (parentCovered :
      TemplateScopeCovered source parentContext (.expression parent))
    (closed : OccurrenceGraphClosed source)
    (edge : DirectChild source (.expression parent) (.statement child))
    (assumptions_mono :
      parentContext.assumptions ⊆ childContext.assumptions) :
    TemplateScopeCovered source childContext (.statement child) := by
  apply TemplateScopeCovered.child parentCovered closed.childHasUniqueParent
    edge assumptions_mono
  intro owner contains initializerEq
  obtain ⟨statement, statementEdge⟩ :=
    InitializedLetBinding.directStatementChild (owner.binding_mem contains)
  have statementEdge' :
      DirectChild source (.statement statement) (.statement child) := by
    simpa [initializerEq] using statementEdge
  have impossible :
      (NodeId.expression parent : NodeId) = .statement statement :=
    closed.childHasUniqueParent edge statementEdge'
  cases impossible

/-- Enter a generalized initializer when the caller identifies every template
rooted at that child with one of the selected binder's qualified predicates.
The source-wide initializer-uniqueness automation is intentionally separate. -/
theorem localSchemeInitializer_of_newRoots
    {source : TypedSource} {context : Context} {parent : NodeId}
    {initializer : ExpressionId} {binder : TypedBinder}
    (parentCovered : TemplateScopeCovered source context parent)
    (uniqueParent : ChildHasUniqueParent source)
    (edge : DirectChild source parent (.expression initializer))
    (newRoots : ∀ owner : LocalSchemeTemplateOwner,
      ContainsLocalSchemeTemplate source owner →
      owner.initializer = .expression initializer →
      owner.requirement ∈ binder.schemeRequirements) :
    TemplateScopeCovered source
      (localSchemeInitializerContext context binder)
      (.expression initializer) := by
  apply child parentCovered uniqueParent edge
  · intro predicate member
    have appended := List.mem_append_left
      (binder.schemeRequirements.map fun requirement =>
        requirement.predicate) member
    simpa [localSchemeInitializerContext, Context.withTypeVariables,
      Context.withAssumptions] using appended
  · intro owner contains initializerEq
    have requirementMem := newRoots owner contains initializerEq
    have mapped : owner.requirement.predicate ∈
        binder.schemeRequirements.map fun requirement =>
          requirement.predicate :=
      List.mem_map.mpr ⟨owner.requirement, requirementMem, rfl⟩
    have appended := List.mem_append_right context.assumptions mapped
    simpa [localSchemeInitializerContext, Context.withTypeVariables,
      Context.withAssumptions] using appended

end TemplateScopeCovered

namespace Reachable

theorem descendant
    {source : TypedSource} {parent child : NodeId}
    (reachable : Reachable source parent)
    (descends : Descends source parent child) :
    Reachable source child := by
  induction descends with
  | direct edge => exact .child reachable edge
  | step edge _ induction => exact induction (.child reachable edge)

/-- A reachable occurrence cannot lie on a cycle when incoming parents are
unique and declaration roots have no incoming edge. -/
theorem not_descends_self_of_unique_parent
    {source : TypedSource}
    (uniqueParent : ChildHasUniqueParent source)
    (rootsHaveNoParent : RootsHaveNoParent source)
    {id : NodeId} (reachable : Reachable source id) :
    ¬ Descends source id id := by
  induction reachable with
  | root member =>
      intro path
      obtain ⟨_, finalEdge, _⟩ := path.final_edge
      exact rootsHaveNoParent member finalEdge
  | @child parent child parentReach edge induction =>
      intro path
      obtain ⟨lastParent, finalEdge, pathPrefix⟩ := path.final_edge
      have lastParentEq : lastParent = parent :=
        uniqueParent finalEdge edge
      subst lastParent
      rcases pathPrefix with childEq | pathPrefix
      · subst child
        exact induction (.direct edge)
      · exact induction (.step edge pathPrefix)

end Reachable

private theorem sublist_flatMap_of_mem
    {alpha beta : Type} (f : alpha → List beta)
    {value : alpha} {values : List alpha} (member : value ∈ values) :
    (f value).Sublist (values.flatMap f) := by
  induction values with
  | nil => simp at member
  | cons head tail induction =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact List.sublist_append_left _ _
      · exact (induction member).trans (List.sublist_append_right _ _)

/-- A globally duplicate-free flattened row cannot contain the same element
in rows belonging to two different outer values. -/
private theorem eq_of_common_mem_of_flatMap_nodup
    {alpha beta : Type} (f : alpha → List beta)
    {values : List alpha} {left right : alpha} {item : beta}
    (unique : (values.flatMap f).Nodup)
    (leftMem : left ∈ values) (rightMem : right ∈ values)
    (leftItem : item ∈ f left) (rightItem : item ∈ f right) :
    left = right := by
  induction values generalizing left right with
  | nil => simp at leftMem
  | cons head tail induction =>
      simp only [List.flatMap_cons, List.nodup_append] at unique
      rcases unique with ⟨_, tailUnique, separated⟩
      simp only [List.mem_cons] at leftMem rightMem
      rcases leftMem with rfl | leftMem
      · rcases rightMem with rfl | rightMem
        · rfl
        · exfalso
          exact separated item leftItem item
            (List.mem_flatMap.mpr ⟨right, rightMem, rightItem⟩) rfl
      · rcases rightMem with rfl | rightMem
        · exfalso
          exact separated item rightItem item
            (List.mem_flatMap.mpr ⟨left, leftMem, leftItem⟩) rfl
        · exact induction tailUnique leftMem rightMem leftItem rightItem

/-- Reachability, unique incoming parents, and parentless roots exclude every
cycle, including cycles hidden behind a nonempty root path. -/
private theorem occurrenceGraphAcyclic_of_reachable_unique_parent
    {source : TypedSource}
    (allNodesReachable : AllNodesReachable source)
    (uniqueParent : ChildHasUniqueParent source)
    (rootsHaveNoParent : RootsHaveNoParent source) :
    OccurrenceGraphAcyclic source := by
  intro id path
  obtain ⟨node, contains⟩ := path.start_node
  have reachable : Reachable source node.id :=
    allNodesReachable node contains.1
  apply reachable.not_descends_self_of_unique_parent uniqueParent
    rootsHaveNoParent
  simpa [contains.2] using path

namespace OccurrenceGraphClosed

private theorem expressionIds_nodup_of_map
    (arguments : List ExpressionId)
    (mappedNodup : (arguments.map NodeId.expression).Nodup) :
    arguments.Nodup := by
  induction arguments with
  | nil => exact .nil
  | cons argument arguments inductionHypothesis =>
      simp only [List.map_cons] at mappedNodup
      have parts := List.nodup_cons.mp mappedNodup
      apply List.nodup_cons.mpr
      constructor
      · intro member
        apply parts.1
        exact List.mem_map.mpr ⟨_, member, rfl⟩
      · exact inductionHypothesis parts.2

/-- Every direct-call argument occupies a distinct child slot.  The stronger
graph invariant also separates the callee from every argument; this projection
exposes the argument-only fact needed by source-order traversal proofs. -/
theorem call_arguments_nodup
    {source : TypedSource} (closed : OccurrenceGraphClosed source)
    {id : ExpressionId} {node : ExpressionNode}
    {callee : ExpressionId} {arguments : List ExpressionId}
    {resolution : CallResolution}
    (contains : ContainsExpression source id node)
    (formEq : node.form = .call callee arguments resolution) :
    arguments.Nodup := by
  have slots := closed.childSlotsUnique (.expression node) contains.1
  simp only [nodeChildIds, Node.references, formEq,
    ExpressionForm.references] at slots
  have mappedNodup : (arguments.map NodeId.expression).Nodup :=
    (List.nodup_cons.mp slots).2
  exact expressionIds_nodup_of_map arguments mappedNodup

/-- The executable forest certificate has only two semantic obligations beyond
base graph well-formedness: every root/child incoming slot is globally unique,
and every retained table node is root-reachable.  These imply all remaining
fields of full occurrence-graph closure. -/
theorem of_wellFormed_incomingUnique_reachable
    {source : TypedSource}
    (wellFormed : OccurrenceGraphWellFormed source)
    (incomingUnique : source.incomingNodeIds.Nodup)
    (allNodesReachable : AllNodesReachable source) :
    OccurrenceGraphClosed source := by
  have incomingUnique' :
      (source.roots ++ source.nodes.flatMap nodeChildIds).Nodup := by
    unfold TypedSource.incomingNodeIds at incomingUnique
    change (source.roots ++ source.nodes.flatMap nodeChildIds).Nodup at incomingUnique
    exact incomingUnique
  have rootsUnique : RootsUnique source :=
    (List.nodup_append.mp incomingUnique').1
  have childrenUnique :
      (source.nodes.flatMap nodeChildIds).Nodup :=
    (List.nodup_append.mp incomingUnique').2.1
  have rootsChildrenDisjoint :=
    (List.nodup_append.mp incomingUnique').2.2
  have childSlotsUnique : ChildSlotsUnique source := by
    intro node member
    exact (sublist_flatMap_of_mem nodeChildIds member).nodup childrenUnique
  have childHasUniqueParent : ChildHasUniqueParent source := by
    intro left right child leftEdge rightEdge
    rcases leftEdge with ⟨leftNode, leftContains, leftChild⟩
    rcases rightEdge with ⟨rightNode, rightContains, rightChild⟩
    have nodeEq : leftNode = rightNode :=
      eq_of_common_mem_of_flatMap_nodup nodeChildIds childrenUnique
        leftContains.1 rightContains.1 leftChild rightChild
    calc
      left = leftNode.id := leftContains.2.symm
      _ = rightNode.id := congrArg Node.id nodeEq
      _ = right := rightContains.2
  have rootsHaveNoParent : RootsHaveNoParent source := by
    intro root parent rootMem edge
    rcases edge with ⟨node, contains, childMem⟩
    have childGlobal :
        root ∈ source.nodes.flatMap nodeChildIds :=
      List.mem_flatMap.mpr ⟨node, contains.1, childMem⟩
    exact rootsChildrenDisjoint root rootMem root childGlobal rfl
  exact {
    wellFormed
    rootsUnique
    childSlotsUnique
    childHasUniqueParent
    rootsHaveNoParent
    allNodesReachable
    acyclic := occurrenceGraphAcyclic_of_reachable_unique_parent
      allNodesReachable childHasUniqueParent rootsHaveNoParent
  }

/-- Every reachable non-root occurrence has exactly one parent.  Existence
comes from reachability; uniqueness is the no-sharing invariant above. -/
theorem unique_parent
    {source : TypedSource} (closed : OccurrenceGraphClosed source)
    {child : NodeId} (reachable : Reachable source child)
    (notRoot : child ∉ source.roots) :
    ∃ parent, DirectChild source parent child ∧
      ∀ candidate, DirectChild source candidate child → candidate = parent := by
  induction reachable with
  | root member => exact False.elim (notRoot member)
  | @child parent child _ edge =>
      refine ⟨parent, edge, ?_⟩
      intro candidate candidateEdge
      exact closed.childHasUniqueParent candidateEdge edge

/-- Every retained non-root node has exactly one parent occurrence. -/
theorem retained_unique_parent
    {source : TypedSource} (closed : OccurrenceGraphClosed source)
    {node : Node} (member : node ∈ source.nodes)
    (notRoot : node.id ∉ source.roots) :
    ∃ parent, DirectChild source parent node.id ∧
      ∀ candidate, DirectChild source candidate node.id →
        candidate = parent :=
  closed.unique_parent (closed.allNodesReachable node member) notRoot

end OccurrenceGraphClosed

end Solcore.SourceSemantics

/-!
## Consolidated module: `Solcore.SourceSemantics.GraphSubstitutionProperties`
-/

/-!
Structural rigid substitution changes only retained type and evidence data.
This module records the complementary graph facts: occurrence identities,
child edges, and roots are unchanged.  These are the structural premises
needed when a generic semantic body is instantiated before source evaluation;
the corresponding local and requirement ownership facts live with the static
substitution theorems in `SubstitutionProperties`.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.StructuralSubstitution

open Frontend.SourceInference
open TypeSystem

@[simp] theorem applyBinder_id
    (substitution : ParameterSubstitution) (binder : TypedBinder) :
    (applyBinder substitution binder).id = binder.id := by
  rfl

@[simp] theorem applyPlaceResolution_projections
    (substitution : ParameterSubstitution) (place : PlaceResolution) :
    (applyPlaceResolution substitution place).projections = place.projections := by
  rfl

@[simp] theorem applyPlaceResolution_references
    (substitution : ParameterSubstitution) (place : PlaceResolution) :
    (applyPlaceResolution substitution place).references = place.references := by
  rfl

@[simp] theorem applyAssignmentResolution_requirements
    (substitution : ParameterSubstitution) (assignment : AssignmentResolution) :
    (applyAssignmentResolution substitution assignment).requirements =
      assignment.requirements := by
  rfl

@[simp] theorem applyAssignmentResolution_placeChildIds
    (substitution : ParameterSubstitution) (assignment : AssignmentResolution) :
    assignmentChildIds (applyAssignmentResolution substitution assignment) =
      assignmentChildIds assignment := by
  rfl

@[simp] theorem applyAssignmentResolution_references
    (substitution : ParameterSubstitution) (assignment : AssignmentResolution) :
    (applyAssignmentResolution substitution assignment).references =
      assignment.references := by
  rfl

@[simp] theorem applyMatchPatternInstruction_binderIds
    (substitution : ParameterSubstitution)
    (instruction : MatchPatternInstruction) :
    patternInstructionBinderIds [applyMatchPatternInstruction substitution
      instruction] = patternInstructionBinderIds [instruction] := by
  cases instruction <;>
    simp [applyMatchPatternInstruction, patternInstructionBinderIds]

@[simp] theorem applyMatchPatternInstructions_binderIds
    (substitution : ParameterSubstitution)
    (instructions : List MatchPatternInstruction) :
    patternInstructionBinderIds
        (instructions.map (applyMatchPatternInstruction substitution)) =
      patternInstructionBinderIds instructions := by
  unfold patternInstructionBinderIds
  rw [List.filterMap_map]
  apply congrArg (fun select => List.filterMap select instructions)
  funext instruction
  cases instruction <;> rfl

@[simp] theorem applyTypedMatchPattern_binderIds
    (substitution : ParameterSubstitution) (pattern : TypedMatchPattern) :
    patternBinderIds (applyTypedMatchPattern substitution pattern) =
      patternBinderIds pattern := by
  cases pattern with
  | mk _ _ resolution =>
      cases resolution <;>
        simp [applyTypedMatchPattern, applyMatchPatternResolution,
          patternBinderIds]

@[simp] theorem applyTypedMatchCase_childIds
    (substitution : ParameterSubstitution) (matchCase : TypedMatchCase) :
    matchCaseChildIds (applyTypedMatchCase substitution matchCase) =
      matchCaseChildIds matchCase := by
  rfl

@[simp] theorem applyTypedMatchCase_references
    (substitution : ParameterSubstitution) (matchCase : TypedMatchCase) :
    (applyTypedMatchCase substitution matchCase).references =
      matchCase.references := by
  rfl

@[simp] theorem applyTypedMatchCases_childIds
    (substitution : ParameterSubstitution) (cases : List TypedMatchCase) :
    (cases.map (applyTypedMatchCase substitution)).flatMap matchCaseChildIds =
      cases.flatMap matchCaseChildIds := by
  induction cases with
  | nil => rfl
  | cons matchCase cases induction => simp [induction]

@[simp] theorem applyTypedMatchCases_references
    (substitution : ParameterSubstitution) (cases : List TypedMatchCase) :
    (cases.map (applyTypedMatchCase substitution)).flatMap
        TypedMatchCase.references =
      cases.flatMap TypedMatchCase.references := by
  induction cases with
  | nil => rfl
  | cons matchCase cases induction => simp [induction]

@[simp] theorem applyMatchResolution_references
    (substitution : ParameterSubstitution) (resolution : MatchResolution) :
    (applyMatchResolution substitution resolution).references =
      resolution.references := by
  simp [applyMatchResolution, MatchResolution.references]

@[simp] theorem applyForItemForm_references
    (substitution : ParameterSubstitution) (item : ForItemForm) :
    (applyForItemForm substitution item).references = item.references := by
  cases item <;> simp [applyForItemForm, ForItemForm.references]

@[simp] theorem applyForItemForm_childIds
    (substitution : ParameterSubstitution) (item : ForItemForm) :
    forItemChildIds (applyForItemForm substitution item) =
      forItemChildIds item := by
  simp [forItemChildIds]

@[simp] theorem applyForItemForms_childIds
    (substitution : ParameterSubstitution) (items : List ForItemForm) :
    (items.map (applyForItemForm substitution)).flatMap forItemChildIds =
      items.flatMap forItemChildIds := by
  induction items with
  | nil => rfl
  | cons item items induction => simp [induction]

@[simp] theorem applyForItemForms_references
    (substitution : ParameterSubstitution) (items : List ForItemForm) :
    (items.map (applyForItemForm substitution)).flatMap
        ForItemForm.references =
      items.flatMap ForItemForm.references := by
  induction items with
  | nil => rfl
  | cons item items induction => simp [induction]

@[simp] theorem applyExpressionForm_references
    (substitution : ParameterSubstitution) (form : ExpressionForm) :
    (applyExpressionForm substitution form).references = form.references := by
  cases form <;> rfl

@[simp] theorem applyExpressionForm_childIds
    (substitution : ParameterSubstitution) (form : ExpressionForm) :
    expressionChildIds (applyExpressionForm substitution form) =
      expressionChildIds form := by
  simp [expressionChildIds]

@[simp] theorem applyStatementForm_references
    (substitution : ParameterSubstitution) (form : StatementForm) :
    (applyStatementForm substitution form).references = form.references := by
  cases form <;>
    simp [applyStatementForm, StatementForm.references]

@[simp] theorem applyStatementForm_childIds
    (substitution : ParameterSubstitution) (form : StatementForm) :
    statementChildIds (applyStatementForm substitution form) =
      statementChildIds form := by
  simp [statementChildIds]

@[simp] theorem applyNode_id
    (substitution : ParameterSubstitution) (node : Node) :
    (applyNode substitution node).id = node.id := by
  cases node <;> rfl

@[simp] theorem applyNode_occurrenceId
    (substitution : ParameterSubstitution) (node : Node) :
    (applyNode substitution node).occurrenceId = node.occurrenceId := by
  cases node <;> rfl

@[simp] theorem applyNode_references
    (substitution : ParameterSubstitution) (node : Node) :
    (applyNode substitution node).references = node.references := by
  cases node <;>
    simp [applyNode, Node.references, applyExpressionNode, applyStatementNode]

@[simp] theorem applyNode_childIds
    (substitution : ParameterSubstitution) (node : Node) :
    nodeChildIds (applyNode substitution node) = nodeChildIds node := by
  simp [nodeChildIds]

@[simp] theorem applyTypedSource_owner
    (substitution : ParameterSubstitution) (source : TypedSource) :
    (applyTypedSource substitution source).owner = source.owner := by
  rfl

@[simp] theorem applyTypedSource_roots
    (substitution : ParameterSubstitution) (source : TypedSource) :
    (applyTypedSource substitution source).roots = source.roots := by
  rfl

@[simp] theorem applyTypedSource_nodeIds
    (substitution : ParameterSubstitution) (source : TypedSource) :
    nodeIds (applyTypedSource substitution source) = nodeIds source := by
  simp [nodeIds, applyTypedSource, List.map_map, Function.comp_def]

@[simp] theorem applyTypedSource_nodeOccurrenceIds
    (substitution : ParameterSubstitution) (source : TypedSource) :
    nodeOccurrenceIds (applyTypedSource substitution source) =
      nodeOccurrenceIds source := by
  simp [nodeOccurrenceIds, applyTypedSource, List.map_map, Function.comp_def]

/-- Structural substitution transports one retained node membership forward. -/
theorem containsNode_applyParameters
    {source : TypedSource} {id : NodeId} {node : Node}
    (substitution : ParameterSubstitution)
    (contains : ContainsNode source id node) :
    ContainsNode (applyTypedSource substitution source) id
      (applyNode substitution node) := by
  exact ⟨List.mem_map.mpr ⟨node, contains.1, rfl⟩, by
    simpa using contains.2⟩

/-- Structural substitution reflects retained node membership because it
preserves every node identity and maps the table pointwise. -/
theorem containsNode_of_applyParameters
    {source : TypedSource} {id : NodeId} {node : Node}
    {substitution : ParameterSubstitution}
    (contains : ContainsNode (applyTypedSource substitution source) id node) :
    ∃ original, ContainsNode source id original ∧
      applyNode substitution original = node := by
  rcases List.mem_map.mp contains.1 with ⟨original, originalMem, rfl⟩
  exact ⟨original, ⟨originalMem, by simpa using contains.2⟩, rfl⟩

theorem directChild_applyParameters
    {source : TypedSource} {parent child : NodeId}
    (substitution : ParameterSubstitution)
    (edge : DirectChild source parent child) :
    DirectChild (applyTypedSource substitution source) parent child := by
  rcases edge with ⟨node, contains, childMem⟩
  exact ⟨applyNode substitution node,
    containsNode_applyParameters substitution contains,
    by simpa using childMem⟩

theorem directChild_of_applyParameters
    {source : TypedSource} {parent child : NodeId}
    {substitution : ParameterSubstitution}
    (edge : DirectChild (applyTypedSource substitution source) parent child) :
    DirectChild source parent child := by
  rcases edge with ⟨node, contains, childMem⟩
  rcases containsNode_of_applyParameters contains with
    ⟨original, originalContains, rfl⟩
  exact ⟨original, originalContains, by simpa using childMem⟩

theorem descends_applyParameters
    {source : TypedSource} {parent child : NodeId}
    (substitution : ParameterSubstitution)
    (path : Descends source parent child) :
    Descends (applyTypedSource substitution source) parent child := by
  induction path with
  | direct edge => exact .direct (directChild_applyParameters substitution edge)
  | step edge _ induction =>
      exact .step (directChild_applyParameters substitution edge) induction

theorem descends_of_applyParameters
    {source : TypedSource} {parent child : NodeId}
    {substitution : ParameterSubstitution}
    (path : Descends (applyTypedSource substitution source) parent child) :
    Descends source parent child := by
  induction path with
  | direct edge => exact .direct (directChild_of_applyParameters edge)
  | step edge _ induction =>
      exact .step (directChild_of_applyParameters edge) induction

theorem reachable_applyParameters
    {source : TypedSource} {id : NodeId}
    (substitution : ParameterSubstitution)
    (reachable : Reachable source id) :
    Reachable (applyTypedSource substitution source) id := by
  induction reachable with
  | root member => exact .root (by simpa using member)
  | child _ edge induction =>
      exact .child induction (directChild_applyParameters substitution edge)

/-- Occurrence-graph closure is invariant under rigid type substitution. -/
theorem OccurrenceGraphClosed.applyParameters
    {source : TypedSource} (substitution : ParameterSubstitution)
    (closed : OccurrenceGraphClosed source) :
    OccurrenceGraphClosed (applyTypedSource substitution source) := by
  refine {
    wellFormed := {
      nodeOccurrencesUnique := by
        simpa [NodeOccurrencesUnique] using
          closed.wellFormed.nodeOccurrencesUnique
      nodesOwned := ?_
      rootsOwned := by simpa [RootsOwned] using closed.wellFormed.rootsOwned
      rootsExist := by simpa [RootsExist] using closed.wellFormed.rootsExist
      childEdgesExist := ?_
    }
    rootsUnique := by simpa [RootsUnique] using closed.rootsUnique
    childSlotsUnique := ?_
    childHasUniqueParent := ?_
    rootsHaveNoParent := ?_
    allNodesReachable := ?_
    acyclic := ?_
  }
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using closed.wellFormed.nodesOwned original originalMem
  · intro node member child childMem
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using closed.wellFormed.childEdgesExist original originalMem child
      (by simpa using childMem)
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using closed.childSlotsUnique original originalMem
  · intro left right child leftEdge rightEdge
    exact closed.childHasUniqueParent
      (directChild_of_applyParameters leftEdge)
      (directChild_of_applyParameters rightEdge)
  · intro root parent rootMem edge
    exact closed.rootsHaveNoParent (by simpa using rootMem)
      (directChild_of_applyParameters edge)
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    have reachable := reachable_applyParameters substitution
      (closed.allNodesReachable original originalMem)
    simpa using reachable
  · intro id path
    exact closed.acyclic id (descends_of_applyParameters path)

end Solcore.SourceSemantics.StructuralSubstitution

/-!
Flexible inference substitution changes only retained type and evidence data.
The occurrence graph therefore transports unchanged when a generalized local
initializer is closed at one use site.
-/

namespace Solcore.SourceSemantics.FlexibleSubstitution

open Frontend.SourceInference
open TypeSystem

@[simp] theorem applyAssignmentResolution_placeChildIds
    (substitution : Substitution) (assignment : AssignmentResolution) :
    assignmentChildIds (assignment.applySubstitution substitution) =
      assignmentChildIds assignment := by
  simp [assignmentChildIds]

@[simp] theorem applyTypedMatchCase_childIds
    (substitution : Substitution) (matchCase : TypedMatchCase) :
    matchCaseChildIds (matchCase.applySubstitution substitution) =
      matchCaseChildIds matchCase := by
  simp [matchCaseChildIds]

@[simp] theorem applyTypedMatchCases_childIds
    (substitution : Substitution) (cases : List TypedMatchCase) :
    (cases.map (TypedMatchCase.applySubstitution substitution)).flatMap
        matchCaseChildIds =
      cases.flatMap matchCaseChildIds := by
  induction cases with
  | nil => rfl
  | cons matchCase cases induction => simp [induction]

@[simp] theorem applyForItemForm_childIds
    (substitution : Substitution) (item : ForItemForm) :
    forItemChildIds (item.applySubstitution substitution) =
      forItemChildIds item := by
  simp [forItemChildIds]

@[simp] theorem applyForItemForms_childIds
    (substitution : Substitution) (items : List ForItemForm) :
    (items.map (ForItemForm.applySubstitution substitution)).flatMap
        forItemChildIds =
      items.flatMap forItemChildIds := by
  induction items with
  | nil => rfl
  | cons item items induction => simp [induction]

@[simp] theorem applyExpressionForm_childIds
    (substitution : Substitution) (form : ExpressionForm) :
    expressionChildIds (form.applySubstitution substitution) =
      expressionChildIds form := by
  simp [expressionChildIds]

@[simp] theorem applyStatementForm_childIds
    (substitution : Substitution) (form : StatementForm) :
    statementChildIds (form.applySubstitution substitution) =
      statementChildIds form := by
  simp [statementChildIds]

@[simp] theorem applyNode_childIds
    (substitution : Substitution) (node : Node) :
    nodeChildIds (node.applySubstitution substitution) = nodeChildIds node := by
  simp [nodeChildIds]

@[simp] theorem applyTypedSource_nodeIds
    (substitution : Substitution) (source : TypedSource) :
    nodeIds (source.applySubstitution substitution) = nodeIds source := by
  simp [nodeIds]

@[simp] theorem applyTypedSource_nodeOccurrenceIds
    (substitution : Substitution) (source : TypedSource) :
    nodeOccurrenceIds (source.applySubstitution substitution) =
      nodeOccurrenceIds source := by
  simp [nodeOccurrenceIds]

/-- Closing flexible types transports an expression occurrence without
changing its category-safe identity. -/
theorem ContainsExpression.applySubstitution
    {source : TypedSource} {id : ExpressionId} {node : ExpressionNode}
    (substitution : Substitution)
    (contains : ContainsExpression source id node) :
    ContainsExpression (source.applySubstitution substitution) id
      (node.applySubstitution substitution) := by
  exact ⟨List.mem_map.mpr ⟨.expression node, contains.1, rfl⟩,
    by simpa using contains.2⟩

/-- Closing flexible types transports a statement occurrence without changing
its category-safe identity. -/
theorem ContainsStatement.applySubstitution
    {source : TypedSource} {id : StatementId} {node : StatementNode}
    (substitution : Substitution)
    (contains : ContainsStatement source id node) :
    ContainsStatement (source.applySubstitution substitution) id
      (node.applySubstitution substitution) := by
  exact ⟨List.mem_map.mpr ⟨.statement node, contains.1, rfl⟩,
    by simpa using contains.2⟩

/-- Flexible substitution transports one retained heterogeneous node. -/
theorem containsNode_applySubstitution
    {source : TypedSource} {id : NodeId} {node : Node}
    (substitution : Substitution)
    (contains : ContainsNode source id node) :
    ContainsNode (source.applySubstitution substitution) id
      (node.applySubstitution substitution) := by
  exact ⟨List.mem_map.mpr ⟨node, contains.1, rfl⟩,
    by simpa using contains.2⟩

/-- Flexible substitution reflects retained node membership because it maps
the table pointwise and preserves every node identity. -/
theorem containsNode_of_applySubstitution
    {source : TypedSource} {id : NodeId} {node : Node}
    {substitution : Substitution}
    (contains : ContainsNode (source.applySubstitution substitution) id node) :
    ∃ original, ContainsNode source id original ∧
      original.applySubstitution substitution = node := by
  rcases List.mem_map.mp contains.1 with ⟨original, originalMem, rfl⟩
  exact ⟨original, ⟨originalMem, by simpa using contains.2⟩, rfl⟩

theorem directChild_applySubstitution
    {source : TypedSource} {parent child : NodeId}
    (substitution : Substitution)
    (edge : DirectChild source parent child) :
    DirectChild (source.applySubstitution substitution) parent child := by
  rcases edge with ⟨node, contains, childMem⟩
  exact ⟨node.applySubstitution substitution,
    containsNode_applySubstitution substitution contains,
    by simpa using childMem⟩

theorem directChild_of_applySubstitution
    {source : TypedSource} {parent child : NodeId}
    {substitution : Substitution}
    (edge : DirectChild (source.applySubstitution substitution) parent child) :
    DirectChild source parent child := by
  rcases edge with ⟨node, contains, childMem⟩
  rcases containsNode_of_applySubstitution contains with
    ⟨original, originalContains, rfl⟩
  exact ⟨original, originalContains, by simpa using childMem⟩

theorem descends_applySubstitution
    {source : TypedSource} {parent child : NodeId}
    (substitution : Substitution)
    (path : Descends source parent child) :
    Descends (source.applySubstitution substitution) parent child := by
  induction path with
  | direct edge =>
      exact .direct (directChild_applySubstitution substitution edge)
  | step edge _ induction =>
      exact .step (directChild_applySubstitution substitution edge) induction

theorem descends_of_applySubstitution
    {source : TypedSource} {parent child : NodeId}
    {substitution : Substitution}
    (path : Descends (source.applySubstitution substitution) parent child) :
    Descends source parent child := by
  induction path with
  | direct edge => exact .direct (directChild_of_applySubstitution edge)
  | step edge _ induction =>
      exact .step (directChild_of_applySubstitution edge) induction

theorem reachable_applySubstitution
    {source : TypedSource} {id : NodeId}
    (substitution : Substitution)
    (reachable : Reachable source id) :
    Reachable (source.applySubstitution substitution) id := by
  induction reachable with
  | root member => exact .root (by simpa using member)
  | child _ edge induction =>
      exact .child induction (directChild_applySubstitution substitution edge)

/-- The initial occurrence-graph well-formedness layer is invariant under
flexible type substitution. -/
theorem OccurrenceGraphWellFormed.applySubstitution
    {source : TypedSource} (substitution : Substitution)
    (wellFormed : OccurrenceGraphWellFormed source) :
    OccurrenceGraphWellFormed (source.applySubstitution substitution) := by
  refine {
    nodeOccurrencesUnique := by
      simpa [NodeOccurrencesUnique] using wellFormed.nodeOccurrencesUnique
    nodesOwned := ?_
    rootsOwned := by simpa [RootsOwned] using wellFormed.rootsOwned
    rootsExist := by simpa [RootsExist] using wellFormed.rootsExist
    childEdgesExist := ?_
  }
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using wellFormed.nodesOwned original originalMem
  · intro node member child childMem
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using wellFormed.childEdgesExist original originalMem child
      (by simpa using childMem)

/-- Full occurrence-graph closure is invariant under flexible type
substitution. -/
theorem OccurrenceGraphClosed.applySubstitution
    {source : TypedSource} (substitution : Substitution)
    (closed : OccurrenceGraphClosed source) :
    OccurrenceGraphClosed (source.applySubstitution substitution) := by
  refine {
    wellFormed :=
      OccurrenceGraphWellFormed.applySubstitution substitution closed.wellFormed
    rootsUnique := by simpa [RootsUnique] using closed.rootsUnique
    childSlotsUnique := ?_
    childHasUniqueParent := ?_
    rootsHaveNoParent := ?_
    allNodesReachable := ?_
    acyclic := ?_
  }
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    simpa using closed.childSlotsUnique original originalMem
  · intro left right child leftEdge rightEdge
    exact closed.childHasUniqueParent
      (directChild_of_applySubstitution leftEdge)
      (directChild_of_applySubstitution rightEdge)
  · intro root parent rootMem edge
    exact closed.rootsHaveNoParent (by simpa using rootMem)
      (directChild_of_applySubstitution edge)
  · intro node member
    rcases List.mem_map.mp member with ⟨original, originalMem, rfl⟩
    have reachable := reachable_applySubstitution substitution
      (closed.allNodesReachable original originalMem)
    simpa using reachable
  · intro id path
    exact closed.acyclic id (descends_of_applySubstitution path)

end Solcore.SourceSemantics.FlexibleSubstitution
