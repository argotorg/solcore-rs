import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaChecks

/-!
# Accepted bodies: the lambda sites of a compiler tree

What a row's compiler tree gives each lambda it lowers at a statement child:
the scope's entries are copied binders, and the emitted code is typed at the
scope's context.

Main declarations:
- `CellAwareInvocationAcceptedLambdaTrees.Tree.lambda_scopes`, from C1 and C2;
- `CellAwareInvocationAcceptedLambdaTrees.Tree.lambda_typed`, from the typing
  of a transparent tree's code (`AcceptedNamedBodyFlow.Tree.Transparent`, which
  every covered tree is by `CellAwareInvocationAcceptedFlow.Covered.transparent`),
  with C1 to C3;
- `CellAwareInvocationAcceptedLambdaTrees.Tree.lambda_scopes_arms` and
  `Tree.lambda_typed_arms`, the same for the lambda children of a tree with C2′
  in place of C2, through `Tree.children_reaches`, which places every child of a
  tree, a match's branches included, among the nodes its statements reach;
- `CellAwareInvocationAcceptedLambdaTrees.Copied.declared` and `Copied.append`,
  the initial scope of a closure body: its lambda's parameters and its creation
  scope.
-/

section
/-! The scopes of a tree's children. Every scope a tree's statements reach is
its initial scope extended by `let` and `for` binders, and inside a match arm
by the arm's pattern binders and hidden scrutinee. With C1 every declared
binder is copied, and with C2 there is no match, so from an initial scope of
copied binders every child's scope holds only copied binders, the form the
lambda heads take as `copiedScope`. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaTrees
open Core Frontend SourceInference
open AcceptedNamedBodyFlow (Tree Items Child keyChildren of_mem_loweredChildren)
open CellAwareInvocationAcceptedLambdaChecks (CopiedBinders MatchFree)

/-- Every entry of a scope is a copied binder of the Source. -/
def Copied (source : TypedSource) (scope : SourceCoreLocalCell.Scope) : Prop :=
  ∀ entry ∈ scope, ∃ binder, CaptureBinders.copiedBinder? source entry.1 = some binder

variable {source : TypedSource}

theorem Copied.cons (copied : CopiedBinders source) {binder : TypedBinder}
    (declared : binder ∈ CaptureBinders.declaredBinders source) {scope : SourceCoreLocalCell.Scope}
    (rest : Copied source scope) (payload : Ty) : Copied source ((binder.id, payload) :: scope) := by
  intro entry member
  rcases List.mem_cons.mp member with same | member
  · subst same
    exact copied binder declared
  · exact rest entry member

/-- The inputs' scope of a row whose inputs are its Source's inputs. -/
theorem Copied.inputs (copied : CopiedBinders source) {inputs : List (TypedBinder × Ty)}
    (members : ∀ input ∈ inputs, input.1 ∈ source.inputs) :
    Copied source (inputs.reverse.map fun binding => (binding.1.id, binding.2)) := by
  intro entry member
  obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
  exact copied input.1 (List.mem_append_left _ (members input (List.mem_reverse.mp inputMember)))

/-- The scope of bindings declared anywhere in the Source, as a lambda's
parameters are. -/
theorem Copied.declared (copied : CopiedBinders source) {bindings : List (TypedBinder × Ty)}
    (members : ∀ binding ∈ bindings, binding.1 ∈ CaptureBinders.declaredBinders source) :
    Copied source (bindings.reverse.map fun binding => (binding.1.id, binding.2)) := by
  intro entry member
  obtain ⟨binding, bindingMember, rfl⟩ := List.mem_map.mp member
  exact copied binding.1 (members binding (List.mem_reverse.mp bindingMember))

/-- Two scopes of copied binders append to one. -/
theorem Copied.append {left right : SourceCoreLocalCell.Scope} (first : Copied source left)
    (second : Copied source right) : Copied source (left ++ right) := by
  intro entry member
  rcases List.mem_append.mp member with member | member
  · exact first entry member
  · exact second entry member

/-- The binder of a `let` statement is declared. -/
theorem let_declared {id : StatementId} {node : StatementNode} (found : source.lookupStatement? id = some node)
    {binder : TypedBinder} {initializer : Option ExpressionId} (form : node.form = .letDecl binder initializer) :
    binder ∈ CaptureBinders.declaredBinders source := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨.statement node, (lookupStatement?_sound found).1, ?_⟩
  simp [CaptureBinders.nodeBinders, form]

/-- The binder of a `let` item of a `for` header is declared. -/
theorem item_declared {id : StatementId} {node : StatementNode} (found : source.lookupStatement? id = some node)
    {initializer post : List ForItemForm} {condition : ExpressionId} {body : List StatementId}
    (form : node.form = .forLoop initializer condition post body) {binder : TypedBinder}
    {value : Option ExpressionId} (member : ForItemForm.letDecl binder value ∈ initializer ++ post) :
    binder ∈ CaptureBinders.declaredBinders source := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨.statement node, (lookupStatement?_sound found).1, ?_⟩
  simp only [CaptureBinders.nodeBinders, form, CaptureBinders.forBinders]
  exact List.mem_filterMap.mpr ⟨_, member, rfl⟩

/-- The children a key list contributes are at a scope of copied binders when
the list's scope is. -/
theorem keyChildren_copied {policy : SourceCoreLoops.Policy} {reasonAt : ExpressionId → Word} {fuel : Nat}
    {scope : SourceCoreLocalCell.Scope} (initial : Copied source scope) :
    ∀ {keys : List (ExpressionId × Ty)} {codes : List SourceCoreBasic.LoweredExpr}
      (generated : DataPatternValues.ListRel
        (DataPlaceCertificates.KeyGenerated policy.lowerExpression fuel source scope reasonAt) keys codes),
      ∀ child ∈ keyChildren (source := source) (reasonAt := reasonAt) fuel scope keys codes generated,
        Copied source child.scope
  | [], [], _, _, member => by simp [keyChildren] at member
  | [], _ :: _, generated, _, _ => by cases generated
  | _ :: _, [], generated, _, _ => by cases generated
  | _ :: _, _ :: _, generated, child, member => by
    cases generated with
    | cons _ remaining =>
      simp only [keyChildren, List.mem_cons] at member
      rcases member with rfl | member
      · exact initial
      · exact keyChildren_copied initial remaining child member

/-- The expression of a key child is an expression a place's projections
read. -/
theorem keyChildren_slot {policy : SourceCoreLoops.Policy} {reasonAt : ExpressionId → Word} {fuel : Nat}
    {scope : SourceCoreLocalCell.Scope} {keys : List (ExpressionId × Ty)} {codes : List SourceCoreBasic.LoweredExpr}
    {generated : DataPatternValues.ListRel
      (DataPlaceCertificates.KeyGenerated policy.lowerExpression fuel source scope reasonAt) keys codes}
    {projections : List PlaceProjection} (ids : keys.map Prod.fst = DataPlaceKeyOrder.sourceKeys projections)
    {child : Child policy source reasonAt}
    (member : child ∈ keyChildren (source := source) (reasonAt := reasonAt) fuel scope keys codes generated) :
    child.expression ∈ CellAwareInvocationAcceptedLambdaChecks.projectionIds projections := by
  have key : child.expression ∈ keys.map Prod.fst := by
    rw [← AcceptedNamedBodyFlow.keyChildren_ids generated]
    exact List.mem_map_of_mem member
  rw [ids] at key
  exact CellAwareInvocationAcceptedLambdaChecks.sourceKeys_subset _ _ key

variable {policy : SourceCoreLoops.Policy} {result : Ty} {reasonAt : ExpressionId → Word}

/-- The children of a `for` header are at copied scopes, and so is its final
scope. -/
theorem Items.lambda_scopes (copied : CopiedBinders source) {site : SourceCoreElaboration.ErrorSite}
    {next : SourceCoreLocalCell.Scope → Except SourceCoreBasic.Error Expr} {finalScope : SourceCoreLocalCell.Scope}
    {finish : Expr} :
    ∀ {fuel : Nat} {scope : SourceCoreLocalCell.Scope} {items : List ForItemForm} {code : Expr}
      (tree : Items policy source site result reasonAt next finalScope finish fuel scope items code),
      (∀ binder value, ForItemForm.letDecl binder value ∈ items → binder ∈ CaptureBinders.declaredBinders source) →
      Copied source scope →
      (∀ child ∈ tree.children, Copied source child.scope) ∧ Copied source finalScope := by
  intro fuel scope items code tree
  induction tree
  case nil same _ =>
    intro _ initial
    exact ⟨fun _ member => by simp [Items.children] at member, same ▸ initial⟩
  case absent binder payload _ _ _ _ _ _ ih =>
    intro declared initial
    obtain ⟨children, final⟩ := ih (fun binder value member => declared binder value (.tail _ member))
      (Copied.cons copied (declared binder none (.head _)) initial payload)
    exact ⟨by simpa [Items.children] using children, final⟩
  case initialized binder expression payload _ _ _ _ _ _ _ _ _ ih =>
    intro declared initial
    obtain ⟨children, final⟩ := ih (fun binder value member => declared binder value (.tail _ member))
      (Copied.cons copied (declared binder (some expression) (.head _)) initial payload)
    simp only [Items.children, List.forall_mem_cons]
    exact ⟨⟨initial, children⟩, final⟩
  case assigning assignment _ expression _ _ _ _ _ ih =>
    intro declared initial
    obtain ⟨children, final⟩ := ih (fun binder value member => declared binder value (.tail _ member)) initial
    refine ⟨fun child member => ?_, final⟩
    simp only [Items.children] at member
    split at member
    · rcases List.mem_append.mp member with member | member
      · exact (of_mem_loweredChildren member).2.1 ▸ initial
      rcases List.mem_append.mp member with member | member
      · exact (of_mem_loweredChildren member).2.1 ▸ initial
      · exact children child member
    · exact children child member
  case bitNotting assignment _ _ _ _ _ ih =>
    intro declared initial
    obtain ⟨children, final⟩ := ih (fun binder value member => declared binder value (.tail _ member)) initial
    refine ⟨fun child member => ?_, final⟩
    simp only [Items.children] at member
    split at member
    · rcases List.mem_append.mp member with member | member
      · exact (of_mem_loweredChildren member).2.1 ▸ initial
      · exact children child member
    · exact children child member
  all_goals
    rename_i ih
    intro declared initial
    obtain ⟨children, final⟩ := ih (fun binder value member => declared binder value (.tail _ member)) initial
    simp only [Items.children, List.forall_mem_cons, List.forall_mem_append]
    repeat' apply And.intro
    all_goals first
      | exact initial
      | assumption
      | exact keyChildren_copied initial _

/-- Every child of a tree of a row's statements is at a scope of copied
binders, from C1, C2 and an initial scope of copied binders. -/
theorem Tree.lambda_scopes
    (reads : ∀ {id : StatementId} {node : StatementNode} {stored : Ty},
      policy.readStatement source id = .ok (node, stored) → source.lookupStatement? id = some node)
    (copied : CopiedBinders source) (matchFree : MatchFree source) :
    ∀ {mode : Bool} {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
      {statements : List StatementId} {code : Expr}
      (tree : Tree policy source result reasonAt mode escaped fuel scope statements code),
      Copied source scope → ∀ child ∈ tree.children, Copied source child.scope := by
  intro mode escaped fuel scope statements code tree
  induction tree
  case initialized _ _ _ _ _ _ _ _ binder _ payload _ _ read form _ _ _ _ _ _ _ ih =>
    intro initial
    simp only [Tree.children, List.forall_mem_cons]
    exact ⟨initial, ih (Copied.cons copied (let_declared (reads read) form) initial payload)⟩
  case absent _ _ _ _ _ _ _ _ binder payload _ _ read form _ _ _ _ ih =>
    intro initial
    simpa [Tree.children] using ih (Copied.cons copied (let_declared (reads read) form) initial payload)
  case matched read form _ _ _ _ _ =>
    intro _ _ _
    exact (matchFree _ (lookupStatement?_sound (reads read)).1 _ form).elim
  case forLoop _ _ _ _ _ _ _ _ initializer _ post _ _ _ _ _ _ _ read form _ _ _ _ initial _ after _ innerIH ih =>
    intro start
    have declared := fun {items : List ForItemForm} (sub : ∀ item ∈ items, item ∈ initializer ++ post)
        (binder : TypedBinder) (value : Option ExpressionId) (member : ForItemForm.letDecl binder value ∈ items) =>
      item_declared (reads read) form (sub _ member)
    obtain ⟨initialChildren, loopCopied⟩ :=
      Items.lambda_scopes copied initial (declared fun item member => List.mem_append_left _ member) start
    obtain ⟨afterChildren, _⟩ :=
      Items.lambda_scopes copied after (declared fun item member => List.mem_append_right _ member) loopCopied
    simp only [Tree.children, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨initialChildren, loopCopied, ⟨innerIH loopCopied, afterChildren⟩, ih start⟩
  all_goals
    intro initial
    simp only [Tree.children, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff,
      implies_true]
    repeat' apply And.intro
    all_goals first
      | exact initial
      | exact keyChildren_copied initial _
      | (apply_assumption <;> exact initial)

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaTrees
end

section
/-! The typing of a tree's lambda children. A tree is transparent when none
of its nodes is an unrefined assignment, `~` update or match, whose code is
the compiler's own, but a `for` header's write to one element, whose code binds
its continuation's (`AcceptedNamedBodyFlow.Tree.Transparent`); every covered
tree is (`CellAwareInvocationAcceptedFlow.Covered.transparent`). From the
typing of a transparent tree's code, every child that is a lambda has its
emitted code typed at its scope's context, the form the lambda heads take as
`typed`: by C3 such a child is the value of a `let`, a return, an expression
statement or a bare assignment, whose code the statement's code binds first,
and every statement list on its way has its code typed by the same
inversions the statement closure uses; C1 excludes generalized `let`s and C2
matches. With C2′ in place of C2 a match may stand among the statements: its
scrutinee is a guarded slot, and every child of its branches is reached from
an arm body or the default body (`Tree.children_reaches`), where C2′ puts no
lambda, so the lambda children of a tree are at scopes of copied binders
(`Tree.lambda_scopes_arms`) and typed (`Tree.lambda_typed_arms`). -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaTrees
open Core Frontend SourceInference
open AcceptedNamedBodyFlow (Tree Items Child keyChildren of_mem_loweredChildren)
open CellAwareInvocationAcceptedLambdaChecks (CopiedBinders MatchFree LambdaSlots isLambda guardedSlots itemSlots
  projectionIds)

variable {policy : SourceCoreLoops.Policy} {source : TypedSource} {result : Ty} {reasonAt : ExpressionId → Word}
  {site : SourceCoreElaboration.ErrorSite} {next : SourceCoreLocalCell.Scope → Except SourceCoreBasic.Error Expr}
  {finalScope : SourceCoreLocalCell.Scope} {finish : Expr}

/-- The computation a language-result bind runs first is typed. -/
theorem bind_head {definitions : DataEnvironment} {context : Core.Context} {output type : Ty}
    {computation body : Expr} (typed : HasType context (LanguageResult.bind output computation body) type definitions) :
    ∃ headType, HasType context computation headType definitions := by
  cases typed with
  | caseE computation _ _ => exact ⟨_, computation⟩

/-- The value an assignment through a place writes is typed. -/
theorem execute_rhs {prepared : SourceCoreCompatibleDataPlaces.Prepared} {reference rhs next : Expr}
    {keys : SourceCoreBasic.LoweredExpr} {output type : Ty} {operator : Option SourceCoreDataPlaces.Modifier}
    {bitNot : Bool} {invalid : Word} {wrap : Option TypeSystem.FixedInteger} {definitions : DataEnvironment}
    {context : Core.Context}
    (typed : HasType context
      (SourceCoreCompatibleDataPlaces.execute prepared reference keys rhs next output operator bitNot invalid wrap)
      type definitions) : ∃ rhsType, HasType context rhs rhsType definitions := by
  cases typed with
  | letE _ first =>
    cases first with
    | caseE _ _ second =>
      cases second with
      | caseE _ _ third =>
        cases third with
        | caseE right _ _ =>
          exact ⟨_, TypedLexicalWhile.Native.remove_front (TypedLexicalWhile.Native.remove_front
            (TypedLexicalWhile.Native.remove_front right))⟩

/-- A declared binder of a Source whose declared binders are copied is
unquantified. -/
theorem monomorphic_of_copied (copied : CopiedBinders source) {binder : TypedBinder}
    (declared : binder ∈ CaptureBinders.declaredBinders source) : binder.scheme.quantified.isEmpty = true := by
  obtain ⟨copy, found⟩ := copied binder declared
  unfold CaptureBinders.copiedBinder? at found
  have present : binder ∈ (CaptureBinders.declaredBinders source).filter
      (fun candidate => decide (candidate.id = binder.id)) := List.mem_filter.mpr ⟨declared, by simp⟩
  split at found
  · rename_i single selected
    rw [selected] at present
    cases List.mem_singleton.mp present
    split at found
    · assumption
    · cases found
  · cases found

/-- The expression of every child of a `for` header is a slot of one of its
items. -/
theorem Items.child_slots {fuel scope items code}
    (tree : Items policy source site result reasonAt next finalScope finish fuel scope items code) :
    ∀ child ∈ tree.children, ∃ item ∈ items, child.expression ∈ itemSlots item := by
  induction tree with
  | nil => intro _ member; simp [Items.children] at member
  | absent _ _ _ ih | bitNotted _ _ _ ih =>
    intro child member
    obtain ⟨item, itemMember, slot⟩ := ih child (by simpa [Items.children] using member)
    exact ⟨item, .tail _ itemMember, slot⟩
  | @assigning _ _ assignment _ _ _ _ _ _ _ ih =>
    intro child member
    simp only [Items.children] at member
    split at member
    · next key single =>
      rcases List.mem_append.mp member with member | member
      · refine ⟨_, .head _, ?_⟩
        rw [(of_mem_loweredChildren member).2.2]
        simp [itemSlots, single, projectionIds]
      rcases List.mem_append.mp member with member | member
      · refine ⟨_, .head _, ?_⟩
        rw [(of_mem_loweredChildren member).2.2]
        simp [itemSlots]
      · obtain ⟨item, itemMember, slot⟩ := ih child member
        exact ⟨item, .tail _ itemMember, slot⟩
    · obtain ⟨item, itemMember, slot⟩ := ih child member
      exact ⟨item, .tail _ itemMember, slot⟩
  | @bitNotting _ _ assignment _ _ _ _ _ ih =>
    intro child member
    simp only [Items.children] at member
    split at member
    · next key single =>
      rcases List.mem_append.mp member with member | member
      · refine ⟨_, .head _, ?_⟩
        rw [(of_mem_loweredChildren member).2.2]
        simp [itemSlots, single, projectionIds]
      · obtain ⟨item, itemMember, slot⟩ := ih child member
        exact ⟨item, .tail _ itemMember, slot⟩
    · obtain ⟨item, itemMember, slot⟩ := ih child member
      exact ⟨item, .tail _ itemMember, slot⟩
  | initialized _ _ _ _ _ _ ih | discard _ _ _ ih | assigned _ _ _ ih =>
    intro child member
    simp only [Items.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨_, .head _, by simp [itemSlots]⟩
    · obtain ⟨item, itemMember, slot⟩ := ih child member
      exact ⟨item, .tail _ itemMember, slot⟩
  | @projectedAssigned _ _ assignment _ _ _ _ _ _ receipt _ ih =>
    intro child member
    simp only [Items.children, List.mem_append, List.mem_cons] at member
    rcases member with member | rfl | member
    · exact ⟨_, .head _, .tail _ (keyChildren_slot receipt.keyIds member)⟩
    · exact ⟨_, .head _, by simp [itemSlots]⟩
    · obtain ⟨item, itemMember, slot⟩ := ih child member
      exact ⟨item, .tail _ itemMember, slot⟩
  | @projectedBitNotted _ _ assignment _ _ _ _ receipt _ ih =>
    intro child member
    simp only [Items.children, List.mem_append] at member
    rcases member with member | member
    · exact ⟨_, .head _, keyChildren_slot receipt.keyIds member⟩
    · obtain ⟨item, itemMember, slot⟩ := ih child member
      exact ⟨item, .tail _ itemMember, slot⟩

open CellAwareInvocationAcceptedLambdaChecks (ArmFree)
open CallableLambdaBodyReachability (Reaches)

/-- A key a place's projections read is an edge of the projections. -/
theorem projectionIds_reference : ∀ (projections : List PlaceProjection) (key : ExpressionId),
    key ∈ projectionIds projections → NodeId.expression key ∈ projections.flatMap PlaceProjection.references
  | [], _, member => by simp [projectionIds] at member
  | .index first :: rest, key, member => by
    simp only [projectionIds, List.filterMap_cons, List.mem_cons] at member
    rw [List.flatMap_cons]
    rcases member with rfl | member
    · simp [PlaceProjection.references]
    · exact List.mem_append_right _ (projectionIds_reference rest key member)
  | .member _ _ :: rest, key, member => by
    simp only [projectionIds, List.filterMap_cons] at member
    rw [List.flatMap_cons]
    exact List.mem_append_right _ (projectionIds_reference rest key member)
  | .element first :: rest, key, member => by
    simp only [projectionIds, List.filterMap_cons, List.mem_cons] at member
    rw [List.flatMap_cons]
    rcases member with rfl | member
    · simp [PlaceProjection.references]
    · exact List.mem_append_right _ (projectionIds_reference rest key member)

/-- A slot of a `for` item is an edge of the item. -/
theorem itemSlots_reference {item : ForItemForm} {expression : ExpressionId}
    (slot : expression ∈ itemSlots item) : NodeId.expression expression ∈ item.references := by
  cases item with
  | letDecl binder initializer =>
    cases initializer with
    | none => cases slot
    | some value =>
      simp only [itemSlots, Option.toList_some, List.mem_singleton] at slot
      subst slot
      simp [ForItemForm.references]
  | expression value =>
    simp only [itemSlots, List.mem_singleton] at slot
    subst slot
    simp [ForItemForm.references]
  | assignValue assignment operator value =>
    simp only [itemSlots, List.mem_cons] at slot
    simp only [ForItemForm.references, AssignmentResolution.references, PlaceResolution.references, List.mem_append,
      List.mem_singleton]
    rcases slot with rfl | slot
    · exact .inr rfl
    · exact .inl (projectionIds_reference _ _ slot)
  | assignBitNot assignment =>
    simp only [ForItemForm.references, AssignmentResolution.references, PlaceResolution.references]
    exact projectionIds_reference _ _ slot

/-- Every child of a tree of statements is reached from roots that reach the
tree's statements: it is an edge of one of them, a match's branches included,
as the scrutinee and the statements of every arm body and default body are
edges of the match. -/
theorem Tree.children_reaches
    (reads : ∀ {id : StatementId} {node : StatementNode} {stored : Ty},
      policy.readStatement source id = .ok (node, stored) → source.lookupStatement? id = some node)
    {roots : List NodeId} :
    ∀ {mode : Bool} {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
      {statements : List StatementId} {code : Expr}
      (tree : Tree policy source result reasonAt mode escaped fuel scope statements code),
      (∀ id ∈ statements, Reaches source roots (.statement id)) →
      ∀ child ∈ tree.children, Reaches source roots (.expression child.expression) := by
  intro mode escaped fuel scope statements code tree
  induction tree with
  | nil | returnUnit | breaking | continuing | boundary | forBoundary =>
    intro _ child member
    simp [Tree.children] at member
  | returning read form _ _ _ _ | tailValue read form _ _ _ _ =>
    intro reached child member
    simp only [Tree.children, List.mem_singleton] at member
    subst member
    exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
  | initialized read form _ _ _ _ _ _ _ ih | assigned read form _ _ _ _ ih | discard read form _ _ _ _ ih
  | valueDiscard read form _ _ _ _ _ ih =>
    intro reached child member
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, AssignmentResolution.references])
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | absent _ _ _ _ _ _ ih | bitNotted _ _ _ _ _ _ ih | assigning _ _ _ _ _ ih | bitNotting _ _ _ _ _ ih
  | matching _ _ _ _ _ ih =>
    intro reached child member
    exact ih (fun id member => reached id (.tail _ member)) child (by simpa [Tree.children] using member)
  | @projectedAssigned mode escaped fuel scope id rest node stored assignment operator expression tail code read form
      _ _ receipt _ ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with member | rfl | member
    · exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp only [StatementForm.references, AssignmentResolution.references, PlaceResolution.references]
        exact List.mem_append_left _ (projectionIds_reference _ _ (keyChildren_slot receipt.keyIds member)))
    · exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @projectedBitNotted mode escaped fuel scope id rest node stored assignment tail code read form _ _ receipt _ ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append] at member
    rcases member with member | member
    · exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp only [StatementForm.references, AssignmentResolution.references, PlaceResolution.references]
        exact projectionIds_reference _ _ (keyChildren_slot receipt.keyIds member))
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @elementAssigned mode escaped fuel scope id rest node stored assignment operator expression tail code read form
      _ _ receipt ih =>
    intro reached child member
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | rfl | member
    · exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp [StatementForm.references, AssignmentResolution.references, PlaceResolution.references, receipt.single,
          PlaceProjection.references])
    · exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @elementBitNotted mode escaped fuel scope id rest node stored assignment tail code read form _ _ receipt ih =>
    intro reached child member
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp [StatementForm.references, AssignmentResolution.references, PlaceResolution.references, receipt.single,
          PlaceProjection.references])
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | block read form _ _ innerIH ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append] at member
    rcases member with member | member
    · exact innerIH (fun id inner => .statement (reached _ (.head _)) (reads read)
        (by rw [form]; exact List.mem_map.mpr ⟨id, inner, rfl⟩)) child member
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @conditional mode escaped fuel scope id rest node stored condition thenBody elseBody thenCode elseCode tail read
      form _ _ _ _ _ _ leftIH rightIH ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with rfl | (member | member) | member
    · exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
    · exact leftIH (fun id inner => .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, inner])) child member
    · exact rightIH (fun id inner => .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, inner])) child member
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @matched mode escaped fuel scope id rest node stored resolution matchedCode tail compilation read form receipt
      branches _ branchIH ih =>
    intro reached child member
    simp only [Tree.children, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at member
    rcases member with rfl | ⟨request, requestMember, childMember⟩ | member
    · exact .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, MatchResolution.references])
    · refine branchIH request requestMember (fun statement inner => .statement (reached _ (.head _)) (reads read) ?_)
        child childMember
      rw [form]
      show NodeId.statement statement ∈ resolution.references
      unfold MatchResolution.references
      rcases receipt.original request requestMember with ⟨arm, armMember, same⟩ | same
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨arm, armMember, List.mem_map.mpr ⟨statement, same ▸ inner, rfl⟩⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨statement, by rw [same, Option.getD_some]; exact inner, rfl⟩)
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @whileLoop mode escaped fuel scope id rest node stored condition body loopCode tail read form _ _ _ _ _ _
      innerIH ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with rfl | member | member
    · exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
    · exact innerIH (fun id inner => .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, inner])) child member
    · exact ih (fun id member => reached id (.tail _ member)) child member
  | @forLoop mode escaped fuel scope id rest node stored initializer condition post body loopScope postScope
      loopCode postCode initialCode tail read form _ _ _ _ initial inner after _ innerIH ih =>
    intro reached child member
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with member | rfl | (member | member) | member
    · obtain ⟨item, itemMember, slot⟩ := Items.child_slots initial child member
      exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp only [StatementForm.references, List.mem_append]
        exact .inl (.inl (.inl (List.mem_flatMap.mpr ⟨item, itemMember, itemSlots_reference slot⟩))))
    · exact .statement (reached _ (.head _)) (reads read) (by rw [form]; simp [StatementForm.references])
    · exact innerIH (fun id inner => .statement (reached _ (.head _)) (reads read)
        (by rw [form]; simp [StatementForm.references, inner])) child member
    · obtain ⟨item, itemMember, slot⟩ := Items.child_slots after child member
      exact .statement (reached _ (.head _)) (reads read) (by
        rw [form]
        simp only [StatementForm.references, List.mem_append]
        exact .inl (.inr (List.mem_flatMap.mpr ⟨item, itemMember, itemSlots_reference slot⟩)))
    · exact ih (fun id member => reached id (.tail _ member)) child member

/-- No child of a branch of a match is a lambda, under C2′: the child is
reached from an arm body or from the default body. -/
theorem matched_child_not_lambda
    (reads : ∀ {id : StatementId} {node : StatementNode} {stored : Ty},
      policy.readStatement source id = .ok (node, stored) → source.lookupStatement? id = some node)
    (armFree : ArmFree source) {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
    {id : StatementId} {node : StatementNode} {stored : Ty} {resolution : MatchResolution}
    {compilation : SourceCoreCompatibleDataMatches.Context} {matchedCode : Expr}
    (read : policy.readStatement source id = .ok (node, stored)) (form : node.form = .matchWith resolution)
    (receipt : AcceptedNamedMatchFlow.Receipt policy compilation source scope id resolution result reasonAt escaped
      fuel matchedCode)
    {request : GenericMatchChildren.Request} (requestMember : request ∈ receipt.requests)
    (branch : Tree policy source result reasonAt false escaped fuel request.scope request.statements request.code)
    {child : Child policy source reasonAt} (childMember : child ∈ branch.children) :
    isLambda source child.expression = false := by
  obtain ⟨armsFree, defaultFree⟩ := armFree _ (lookupStatement?_sound (reads read)).1 _ form
  have reached := Tree.children_reaches reads branch (fun statement inner => .root (List.mem_map.mpr
    ⟨statement, inner, rfl⟩)) child childMember
  rcases receipt.original request requestMember with ⟨arm, armMember, same⟩ | same
  · rw [same] at reached
    exact armsFree arm armMember _ reached
  · exact defaultFree _ (by rw [same, Option.getD_some]; exact reached)

/-- Every lambda child of a tree of a row's statements is at a scope of copied
binders, from C1, C2′ and an initial scope of copied binders: children inside
a match's branches, whose scopes hold the hidden scrutinee, are not lambdas. -/
theorem Tree.lambda_scopes_arms
    (reads : ∀ {id : StatementId} {node : StatementNode} {stored : Ty},
      policy.readStatement source id = .ok (node, stored) → source.lookupStatement? id = some node)
    (copied : CopiedBinders source) (armFree : ArmFree source) :
    ∀ {mode : Bool} {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
      {statements : List StatementId} {code : Expr}
      (tree : Tree policy source result reasonAt mode escaped fuel scope statements code),
      Copied source scope → ∀ child ∈ tree.children, isLambda source child.expression = true →
        Copied source child.scope := by
  intro mode escaped fuel scope statements code tree
  induction tree
  case initialized _ _ _ _ _ _ _ _ binder _ payload _ _ read form _ _ _ _ _ _ _ ih =>
    intro initial
    simp only [Tree.children, List.forall_mem_cons]
    exact ⟨fun _ => initial, ih (Copied.cons copied (let_declared (reads read) form) initial payload)⟩
  case absent _ _ _ _ _ _ _ _ binder payload _ _ read form _ _ _ _ ih =>
    intro initial
    simpa [Tree.children] using ih (Copied.cons copied (let_declared (reads read) form) initial payload)
  case matched read form receipt branches _ _ ih =>
    intro initial child member lambda
    simp only [Tree.children, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at member
    rcases member with rfl | ⟨request, requestMember, childMember⟩ | member
    · exact initial
    · rw [matched_child_not_lambda reads armFree read form receipt requestMember (branches request requestMember)
        childMember] at lambda
      cases lambda
    · exact ih initial child member lambda
  case forLoop _ _ _ _ _ _ _ _ initializer _ post _ _ _ _ _ _ _ read form _ _ _ _ initial _ after _ innerIH ih =>
    intro start
    have declared := fun {items : List ForItemForm} (sub : ∀ item ∈ items, item ∈ initializer ++ post)
        (binder : TypedBinder) (value : Option ExpressionId) (member : ForItemForm.letDecl binder value ∈ items) =>
      item_declared (reads read) form (sub _ member)
    obtain ⟨initialChildren, loopCopied⟩ :=
      Items.lambda_scopes copied initial (declared fun item member => List.mem_append_left _ member) start
    obtain ⟨afterChildren, _⟩ :=
      Items.lambda_scopes copied after (declared fun item member => List.mem_append_right _ member) loopCopied
    simp only [Tree.children, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨fun child member _ => initialChildren child member, fun _ => loopCopied,
      ⟨innerIH loopCopied, fun child member _ => afterChildren child member⟩, ih start⟩
  all_goals
    intro initial
    simp only [Tree.children, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff,
      implies_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ => initial
      | exact fun child member _ => keyChildren_copied initial _ child member
      | (apply_assumption <;> exact initial)

variable {whole : SourceCoreUnifiedCompilation.Compiled} {bodyRelation : ActualBodyInvocation.BodyRelation}

/-- The continuation of an element write is typed. -/
theorem element_continuation {context : SourceCoreCompatibleDataPlaces.Context}
    {expression : SourceCoreCompatibleDataPlaces.ExpressionLowerer} {fuel : Nat} {writeSource : TypedSource}
    {scope : SourceCoreLocalCell.Scope} {writeSite : SourceCoreElaboration.ErrorSite}
    {assignment : AssignmentResolution}
    {operator : Syntax.ValueAssignOp} {rhs : Option ExpressionId} {outputType : Ty} {continuation : Expr}
    {reasons : ExpressionId → Word} {invalidProjection invalidOperand : Word} {key : ExpressionId} {code : Expr}
    (generated : CompatibleElementWrites.Generated context expression fuel writeSource scope writeSite assignment
      operator rhs outputType continuation reasons invalidProjection invalidOperand key code)
    {definitions : DataEnvironment} {typingContext : Core.Context} {type : Ty}
    (typed : HasType typingContext code type definitions) : HasType typingContext continuation type definitions := by
  cases generated
  exact CompatibleElementWrites.code_continuation typed

/-- The final continuation of a transparent `for` header is typed at the
header's final scope. A raw write to one element binds its continuation as a
refined one does, through its receipt, which the body's policies rebuild. -/
theorem Items.finish_typed (index : ActualBodyInvocation.Index whole bodyRelation)
    (copied : CopiedBinders index.compilerSource) {next : SourceCoreLocalCell.Scope → Except SourceCoreBasic.Error Expr}
    {administrative : Core.Context} :
    ∀ {fuel scope items code}
      (tree : Items index.policy index.compilerSource site index.result index.reasonAt next finalScope finish fuel
        scope items code),
      tree.Transparent →
      (∀ binder value, ForItemForm.letDecl binder value ∈ items →
        binder ∈ CaptureBinders.declaredBinders index.compilerSource) →
      (∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) code nativeType
        whole.indexed.layouts.definitions) →
      ∃ nativeType, HasType (SourceCoreLocalCell.coreContext finalScope ++ administrative) finish nativeType
        whole.indexed.layouts.definitions := by
  intro fuel scope items code tree
  induction tree with
  | nil same _ =>
    intro _ _ typed
    exact same ▸ typed
  | @absent fuel scope binder payload rest tail code projected remaining allocated ih =>
    intro transparent declared typed
    obtain ⟨allocation, annotation, sameAllocation, emitted⟩ := index.let_uninitialized_receipt allocated
    obtain ⟨_, native⟩ := typed
    exact ih transparent (fun binder value member => declared binder value (.tail _ member))
      ⟨_, TypedLexicalWhile.Native.absent_child allocation annotation sameAllocation (emitted ▸ native)⟩
  | @initialized fuel scope binder expression payload rest tail code projected child generated childType remaining
      allocated ih =>
    intro transparent declared typed
    split at allocated
    · obtain ⟨allocation, annotation, sameAllocation, emitted⟩ := index.let_initialized_receipt allocated
      obtain ⟨_, native⟩ := typed
      exact ih transparent (fun binder value member => declared binder value (.tail _ member))
        ⟨_, TypedLexicalWhile.Native.initialized_child allocation annotation sameAllocation (emitted ▸ native)⟩
    · rename_i polymorphic
      exact (polymorphic (monomorphic_of_copied copied (declared binder (some expression) (.head _)))).elim
  | discard child generated remaining ih =>
    intro transparent declared typed
    obtain ⟨_, native⟩ := typed
    exact ih transparent (fun binder value member => declared binder value (.tail _ member))
      (TypedLexicalWhile.Native.discard_child native)
  | @assigning fuel scope assignment operator expression rest tail code remaining accepted ih =>
    intro transparent declared typed
    obtain ⟨⟨profile, key, single⟩, transparent⟩ := transparent
    obtain ⟨receipt⟩ := AcceptedElementAssignmentReceipt.of_accepted index.assignment_policy profile single accepted
    obtain ⟨_, native⟩ := typed
    exact ih transparent (fun binder value member => declared binder value (.tail _ member))
      ⟨_, element_continuation receipt.generated native⟩
  | @bitNotting fuel scope assignment rest tail code remaining accepted ih =>
    intro transparent declared typed
    obtain ⟨⟨profile, key, single⟩, transparent⟩ := transparent
    have unary := index.bitNot_policy
    have lowered := accepted
    simp only [SourceCoreLoops.lowerForItems, unary, remaining.accepted, bind, Except.bind] at lowered
    obtain ⟨receipt⟩ := AcceptedElementBitNotReceipt.of_accepted unary profile single unary lowered
    obtain ⟨_, native⟩ := typed
    exact ih transparent (fun binder value member => declared binder value (.tail _ member))
      ⟨_, element_continuation receipt.generated native⟩
  | assigned remaining receipt _ ih | projectedAssigned remaining receipt _ ih | bitNotted remaining receipt _ ih
  | projectedBitNotted remaining receipt _ ih =>
    intro transparent declared typed
    obtain ⟨_, native⟩ := typed
    rw [receipt.emitted] at native
    exact ih transparent (fun binder value member => declared binder value (.tail _ member))
      ⟨_, TypedImperative.Native.execute_continuation native⟩

/-- A lambda at a guarded slot contradicts C3. -/
private theorem guarded_absurd {source : TypedSource} (slots : LambdaSlots source) {id : StatementId}
    {node : StatementNode} (found : source.lookupStatement? id = some node) {expression : ExpressionId}
    (slot : expression ∈ guardedSlots node.form) (lambda : isLambda source expression = true) : False := by
  have clear := slots node (lookupStatement?_sound found).1 expression slot
  rw [clear] at lambda
  cases lambda

/-- Every lambda child of a transparent tree of a row's statements has its
emitted code typed at its scope's context, from the typing of the tree's code,
C1, C2′ and C3: a match's scrutinee is a guarded slot, and no child of its
branches is a lambda. -/
theorem Tree.lambda_typed_arms (index : ActualBodyInvocation.Index whole bodyRelation)
    (copied : CopiedBinders index.compilerSource) (armFree : ArmFree index.compilerSource)
    (slots : LambdaSlots index.compilerSource) {administrative : Core.Context} :
    ∀ {mode : Bool} {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
      {statements : List StatementId} {code : Expr}
      (tree : Tree index.policy index.compilerSource index.result index.reasonAt mode escaped fuel scope statements
        code),
      tree.Transparent →
      (∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) code nativeType
        whole.indexed.layouts.definitions) →
      ∀ child ∈ tree.children, isLambda index.compilerSource child.expression = true →
        ∃ nativeType, HasType (SourceCoreLocalCell.coreContext child.scope ++ administrative)
          child.lowered.expression nativeType whole.indexed.layouts.definitions := by
  have reads : ∀ {id : StatementId} {node : StatementNode} {stored : Ty},
      index.policy.readStatement index.compilerSource id = .ok (node, stored) →
      index.compilerSource.lookupStatement? id = some node :=
    fun read => AcceptedNamedBodyFlow.read_found (index.statement_reader ▸ read)
  intro mode escaped fuel scope statements code tree
  induction tree with
  | nil | returnUnit | breaking | continuing | boundary | forBoundary =>
    intro _ _ child member
    simp [Tree.children] at member
  | returning _ _ _ _ _ _ | tailValue _ _ _ _ _ _ =>
    intro _ typed other member _
    simp only [Tree.children, List.mem_singleton] at member
    subst member
    obtain ⟨_, native⟩ := typed
    exact bind_head native
  | @initialized mode escaped fuel scope id rest node stored binder expression payload tail code read form
      statementType projected child generated childType remaining allocated ih =>
    intro transparent typed other member lambda
    split at allocated
    · obtain ⟨allocation, annotation, sameAllocation, emitted⟩ := index.let_initialized_receipt allocated
      obtain ⟨_, native⟩ := typed
      rw [emitted] at native
      simp only [Tree.children, List.mem_cons] at member
      rcases member with rfl | member
      · exact bind_head native
      · exact ih transparent
          ⟨_, TypedLexicalWhile.Native.initialized_child allocation annotation sameAllocation native⟩ other member
          lambda
    · rename_i polymorphic
      exact (polymorphic (monomorphic_of_copied copied (let_declared (reads read) form))).elim
  | absent _ _ _ _ _ allocated ih =>
    intro transparent typed other member lambda
    obtain ⟨allocation, annotation, sameAllocation, emitted⟩ := index.let_uninitialized_receipt allocated
    obtain ⟨_, native⟩ := typed
    exact ih transparent
      ⟨_, TypedLexicalWhile.Native.absent_child allocation annotation sameAllocation (emitted ▸ native)⟩ other
      (by simpa [Tree.children] using member) lambda
  | assigning | bitNotting | matching => intro transparent; cases transparent
  | assigned _ _ _ _ receipt _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    rw [receipt.emitted] at native
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact execute_rhs native
    · exact ih transparent ⟨_, TypedImperative.Native.execute_continuation native⟩ other member lambda
  | @projectedAssigned mode escaped fuel scope id rest node stored assignment operator expression tail code read form
      _ _ receipt _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    rw [receipt.emitted] at native
    have guarded : guardedSlots node.form = expression :: projectionIds assignment.target.projections := by
      rw [form]
      simp [guardedSlots, List.isEmpty_iff, receipt.projected]
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with member | rfl | member
    · exact (guarded_absurd slots (reads read) (guarded ▸ .tail _ (keyChildren_slot receipt.keyIds member))
        lambda).elim
    · exact (guarded_absurd slots (reads read) (guarded ▸ .head _) lambda).elim
    · exact ih transparent ⟨_, TypedImperative.Native.execute_continuation native⟩ other member lambda
  | bitNotted _ _ _ _ receipt _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    rw [receipt.emitted] at native
    exact ih transparent ⟨_, TypedImperative.Native.execute_continuation native⟩ other
      (by simpa [Tree.children] using member) lambda
  | @projectedBitNotted mode escaped fuel scope id rest node stored assignment tail code read form _ _ receipt _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    rw [receipt.emitted] at native
    have guarded : guardedSlots node.form = projectionIds assignment.target.projections := by
      rw [form]
      rfl
    simp only [Tree.children, List.mem_append] at member
    rcases member with member | member
    · exact (guarded_absurd slots (reads read) (guarded ▸ keyChildren_slot receipt.keyIds member) lambda).elim
    · exact ih transparent ⟨_, TypedImperative.Native.execute_continuation native⟩ other member lambda
  | @elementAssigned mode escaped fuel scope id rest node stored assignment operator expression tail code read form
      _ _ receipt ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    have guarded : guardedSlots node.form = [expression, receipt.key] := by
      rw [form]
      simp [guardedSlots, receipt.single, projectionIds]
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | rfl | member
    · exact (guarded_absurd slots (reads read) (guarded ▸ .tail _ (.head _)) lambda).elim
    · exact (guarded_absurd slots (reads read) (guarded ▸ .head _) lambda).elim
    · exact ih transparent ⟨_, element_continuation receipt.generated native⟩ other member lambda
  | @elementBitNotted mode escaped fuel scope id rest node stored assignment tail code read form _ _ receipt ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    have guarded : guardedSlots node.form = [receipt.key] := by
      rw [form]
      simp [guardedSlots, receipt.single, projectionIds]
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact (guarded_absurd slots (reads read) (guarded ▸ .head _) lambda).elim
    · exact ih transparent ⟨_, element_continuation receipt.generated native⟩ other member lambda
  | discard _ _ _ _ _ _ ih | valueDiscard _ _ _ _ _ _ _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    simp only [Tree.children, List.mem_cons] at member
    rcases member with rfl | member
    · exact bind_head native
    · exact ih transparent (TypedLexicalWhile.Native.discard_child native) other member lambda
  | block _ _ _ _ innerIH ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    obtain ⟨innerNative, tailNative⟩ := TypedLexicalWhile.Native.sequence_children native
    simp only [Tree.children, List.mem_append] at member
    rcases member with member | member
    · exact innerIH transparent.1 innerNative other member lambda
    · exact ih transparent.2 tailNative other member lambda
  | @conditional mode escaped fuel scope id rest node stored condition thenBody elseBody thenCode elseCode tail read
      form _ _ _ _ _ _ leftIH rightIH ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    obtain ⟨⟨_, branchNative⟩, tailNative⟩ := TypedLexicalWhile.Native.sequence_children native
    obtain ⟨thenNative, elseNative⟩ := TypedLexicalWhile.Native.conditional_children branchNative
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with rfl | (member | member) | member
    · exact (guarded_absurd slots (reads read) (by rw [form]; exact .head _) lambda).elim
    · exact leftIH transparent.1 thenNative other member lambda
    · exact rightIH transparent.2.1 elseNative other member lambda
    · exact ih transparent.2.2 tailNative other member lambda
  | matched read form receipt branches _ _ ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    obtain ⟨_, tailNative⟩ := TypedLexicalWhile.Native.sequence_children native
    simp only [Tree.children, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at member
    rcases member with rfl | ⟨request, requestMember, childMember⟩ | member
    · exact (guarded_absurd slots (reads read) (by rw [form]; exact .head _) lambda).elim
    · rw [matched_child_not_lambda reads armFree read form receipt requestMember (branches request requestMember)
        childMember] at lambda
      cases lambda
    · exact ih transparent.2 tailNative other member lambda
  | @whileLoop mode escaped fuel scope id rest node stored condition body loopCode tail read form _ _ _ _ _ _
      innerIH ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    obtain ⟨⟨_, loopNative⟩, tailNative⟩ := TypedLexicalWhile.Native.sequence_children native
    obtain ⟨bodyNative, _⟩ := TypedLexicalWhile.Native.while_body loopNative
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with rfl | member | member
    · exact (guarded_absurd slots (reads read) (by rw [form]; exact .head _) lambda).elim
    · exact innerIH transparent.1 bodyNative other member lambda
    · exact ih transparent.2 tailNative other member lambda
  | @forLoop mode escaped fuel scope id rest node stored initializer condition post body loopScope postScope
      loopCode postCode initialCode tail read form _ child _ _ initial inner after _ innerIH ih =>
    intro transparent typed other member lambda
    obtain ⟨_, native⟩ := typed
    obtain ⟨initialNative, tailNative⟩ := TypedLexicalWhile.Native.sequence_children native
    have declared := fun {items : List ForItemForm} (sub : ∀ item ∈ items, item ∈ initializer ++ post)
        (binder : TypedBinder) (value : Option ExpressionId) (member : ForItemForm.letDecl binder value ∈ items) =>
      item_declared (reads read) form (sub _ member)
    have itemSlot : ∀ item ∈ initializer ++ post, ∀ expression ∈ itemSlots item,
        expression ∈ guardedSlots node.form := by
      intro item itemMember expression slot
      rw [form]
      exact .tail _ (List.mem_flatMap.mpr ⟨item, itemMember, slot⟩)
    simp only [Tree.children, List.mem_append, List.mem_cons] at member
    rcases member with member | rfl | (member | member) | member
    · obtain ⟨item, itemMember, slot⟩ := Items.child_slots initial other member
      exact (guarded_absurd slots (reads read) (itemSlot item (List.mem_append_left _ itemMember) _ slot)
        lambda).elim
    · exact (guarded_absurd slots (reads read) (by rw [form]; exact .head _) lambda).elim
    · obtain ⟨_, loopNative⟩ := Items.finish_typed index copied initial transparent.1
        (declared fun item member => List.mem_append_left _ member) initialNative
      obtain ⟨bodyNative, _, _⟩ := TypedImperativeFor.Native.iterate_children loopNative
      exact innerIH transparent.2.1 bodyNative other member lambda
    · obtain ⟨item, itemMember, slot⟩ := Items.child_slots after other member
      exact (guarded_absurd slots (reads read) (itemSlot item (List.mem_append_right _ itemMember) _ slot)
        lambda).elim
    · exact ih transparent.2.2.2 tailNative other member lambda

/-- Every lambda child of a transparent tree of a row's statements has its
emitted code typed at its scope's context, from the typing of the tree's code,
C1, C2 and C3. -/
theorem Tree.lambda_typed (index : ActualBodyInvocation.Index whole bodyRelation)
    (copied : CopiedBinders index.compilerSource) (matchFree : MatchFree index.compilerSource)
    (slots : LambdaSlots index.compilerSource) {administrative : Core.Context} :
    ∀ {mode : Bool} {escaped : Word} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
      {statements : List StatementId} {code : Expr}
      (tree : Tree index.policy index.compilerSource index.result index.reasonAt mode escaped fuel scope statements
        code),
      tree.Transparent →
      (∃ nativeType, HasType (SourceCoreLocalCell.coreContext scope ++ administrative) code nativeType
        whole.indexed.layouts.definitions) →
      ∀ child ∈ tree.children, isLambda index.compilerSource child.expression = true →
        ∃ nativeType, HasType (SourceCoreLocalCell.coreContext child.scope ++ administrative)
          child.lowered.expression nativeType whole.indexed.layouts.definitions := by
  exact Tree.lambda_typed_arms index copied matchFree.armFree slots

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaTrees
end
