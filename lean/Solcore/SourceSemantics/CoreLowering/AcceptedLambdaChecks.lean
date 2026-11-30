import Solcore.SourceSemantics.CoreLowering.AcceptedNestedCalls
import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaSites
import Solcore.SourceSemantics.CoreLowering.AcceptedShapes

/-!
# Accepted bodies: the lambda check

The finite check of a named row whose body forms closures, as
`CellAwareInvocationAcceptedNestedCheck` checks the nested sites. A row passes
when every expression node is a nested site, a rejected reference or a lambda
site (`ClosedLambda`), and, when it has an accepted lambda site, the whole-row
checks hold (`LambdaChecks`).

Main declarations:
- `CellAwareInvocationAcceptedLambdaChecks.LambdaChecks`, the whole-row checks
  C1 to C5, vacuous for a row without an accepted lambda site, with
  `CellAwareInvocationAcceptedLambdaChecks.lambdaChecks?`;
- `CellAwareInvocationAcceptedLambdaChecks.LambdaChecksArms`, the same with
  C2′ (`ArmFree`, no lambda in a match arm or default body) in place of C2,
  which the first gives (`LambdaChecks.arms`);
- `CellAwareInvocationAcceptedLambdaChecks.LambdaChecksNested`, the checks C1,
  C2′, C3 and C5 without C4, so that a lambda body may form closures, which the
  second gives (`LambdaChecksArms.nested`), with `wholeNested?`;
- `CellAwareInvocationAcceptedLambdaChecks.ClosedLambda`, every accepted
  expression a nested site or a lambda site, with
  `CellAwareInvocationAcceptedLambdaChecks.lambdaNodes?` and
  `CellAwareInvocationAcceptedLambdaChecks.closedLambda`.
-/

section
/-! Syntactic conditions on a row's Source. C1, `CopiedBinders`: every declared
binder is the only declaration of its identifier and unquantified, so a closure
copies it. C2, `MatchFree`: no `match` statement, so no hidden scrutinee is in
scope. C3, `LambdaSlots`: no lambda stands at a statement's guarded slot, a
condition, a scrutinee, a `for` item, a key or the value of an assignment
through a projection; with the nested sites, which close under their children,
a lambda stands only as the value of a `let`, a return, an expression statement
or a bare assignment. C4, `LambdaBodiesFree`: no lambda is reached from a
lambda's body. C5, `LambdaBodiesShaped`: every lambda's body has the statement
shape the closure-body coverage needs. C2′, `ArmFree`, weaker than C2: no
lambda is reached from a match arm's body or default body. Each has a sound
decision. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
open Core Frontend SourceInference
open CellAwareInvocationAcceptedBodyShape (Shape shapeWith?)
open CallableLambdaBodyReachability (Reaches)

/-- The node at an identifier is a lambda. -/
def isLambda (source : TypedSource) (id : ExpressionId) : Bool :=
  match source.lookupExpression? id with
  | some node => match node.form with
    | .lambda .. => true
    | _ => false
  | none => false

theorem isLambda_of_form {source : TypedSource} {id : ExpressionId} {node : ExpressionNode}
    (found : source.lookupExpression? id = some node) {parameters : List TypedBinder} {result : TypeSystem.Ty}
    {body : List StatementId} (form : node.form = .lambda parameters result body) : isLambda source id = true := by
  simp [isLambda, found, form]

/-- The expressions a place's projections read. -/
def projectionIds (projections : List PlaceProjection) : List ExpressionId :=
  projections.filterMap fun
    | .index key => some key
    | .element index => some index
    | _ => none

theorem sourceKeys_subset : ∀ (projections : List PlaceProjection),
    ∀ key ∈ DataPlaceKeyOrder.sourceKeys projections, key ∈ projectionIds projections
  | [] => by simp [DataPlaceKeyOrder.sourceKeys]
  | .member _ _ :: rest => by
    intro key member
    simpa [DataPlaceKeyOrder.sourceKeys, projectionIds] using sourceKeys_subset rest key member
  | .index first :: rest => by
    intro key member
    simp only [DataPlaceKeyOrder.sourceKeys, List.mem_cons] at member
    rcases member with same | member
    · simp [projectionIds, same]
    · have inner := sourceKeys_subset rest key member
      simp only [projectionIds, List.filterMap_cons, List.mem_cons] at inner ⊢
      exact .inr inner
  | .element _ :: _ => by simp [DataPlaceKeyOrder.sourceKeys]

/-- The expressions of a `for` item. -/
def itemSlots : ForItemForm → List ExpressionId
  | .letDecl _ initializer => initializer.toList
  | .expression expression => [expression]
  | .assignValue assignment _ value => value :: projectionIds assignment.target.projections
  | .assignBitNot assignment => projectionIds assignment.target.projections

/-- The guarded slots of a statement form, where no lambda may stand. -/
def guardedSlots : StatementForm → List ExpressionId
  | .assignValue assignment _ value =>
      if assignment.target.projections.isEmpty then [] else value :: projectionIds assignment.target.projections
  | .assignBitNot assignment => projectionIds assignment.target.projections
  | .ifThen condition _ _ => [condition]
  | .matchWith resolution => [resolution.scrutinee]
  | .forLoop initializer condition post _ => condition :: (initializer ++ post).flatMap itemSlots
  | .whileLoop condition _ => [condition]
  | _ => []

/-- C1: every declared binder is copied. -/
def CopiedBinders (source : TypedSource) : Prop :=
  ∀ binder ∈ CaptureBinders.declaredBinders source, ∃ copy, CaptureBinders.copiedBinder? source binder.id = some copy

instance (source : TypedSource) : Decidable (CopiedBinders source) :=
  decidable_of_iff ((CaptureBinders.declaredBinders source).all
      (fun binder => (CaptureBinders.copiedBinder? source binder.id).isSome) = true)
    (by simp [CopiedBinders, Option.isSome_iff_exists])

/-- C2: no `match` statement. -/
def MatchFree (source : TypedSource) : Prop :=
  ∀ statement : StatementNode, Node.statement statement ∈ source.nodes →
    ∀ resolution, statement.form ≠ .matchWith resolution

private def matchFree? : Node → Bool
  | .statement statement => match statement.form with
    | .matchWith _ => false
    | _ => true
  | .expression _ => true

instance (source : TypedSource) : Decidable (MatchFree source) :=
  decidable_of_iff (source.nodes.all matchFree? = true) (by
    simp only [List.all_eq_true, MatchFree]
    constructor
    · intro clear statement member resolution same
      have checked := clear _ member
      simp [matchFree?, same] at checked
    · intro clear node member
      cases node with
      | expression _ => rfl
      | statement statement =>
        simp only [matchFree?]
        split
        · rename_i resolution same
          exact absurd same (clear statement member resolution)
        · rfl)

/-- C3: no lambda stands at a guarded slot. -/
def LambdaSlots (source : TypedSource) : Prop :=
  ∀ statement : StatementNode, Node.statement statement ∈ source.nodes →
    ∀ id ∈ guardedSlots statement.form, isLambda source id = false

private def slotsClear? (source : TypedSource) : Node → Bool
  | .statement statement => (guardedSlots statement.form).all fun id => !isLambda source id
  | .expression _ => true

instance (source : TypedSource) : Decidable (LambdaSlots source) :=
  decidable_of_iff (source.nodes.all (slotsClear? source) = true) (by
    simp only [List.all_eq_true, LambdaSlots]
    constructor
    · intro clear statement member id slot
      have checked := clear _ member
      simp only [slotsClear?, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at checked
      exact checked id slot
    · intro clear node member
      cases node with
      | expression _ => rfl
      | statement statement =>
        simp only [slotsClear?, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
        exact clear statement member)

/-- The direct edges of a node. -/
def edges (source : TypedSource) : NodeId → List NodeId
  | .expression id => match source.lookupExpression? id with
    | some node => node.form.references
    | none => []
  | .statement id => match source.lookupStatement? id with
    | some node => node.form.references
    | none => []

/-- Bounded saturation of a node list under the edges. -/
def expand (source : TypedSource) : Nat → List NodeId → List NodeId
  | 0, ids => ids
  | fuel + 1, ids => expand source fuel (ids ++ (ids.flatMap (edges source)).filter (fun id => id ∉ ids))

theorem expand_roots (source : TypedSource) :
    ∀ (fuel : Nat) (ids : List NodeId), ∀ id ∈ ids, id ∈ expand source fuel ids
  | 0, _, _, member => member
  | fuel + 1, _, id, member => expand_roots source fuel _ id (List.mem_append_left _ member)

/-- A node list closed under the edges. -/
def Closed (source : TypedSource) (ids : List NodeId) : Prop :=
  ∀ id ∈ ids, ∀ child ∈ edges source id, child ∈ ids

instance (source : TypedSource) (ids : List NodeId) : Decidable (Closed source ids) :=
  inferInstanceAs (Decidable (∀ id ∈ ids, ∀ child ∈ edges source id, child ∈ ids))

/-- Every node reached from roots inside a closed list is in it. -/
theorem Closed.reaches {source : TypedSource} {roots ids : List NodeId} (closed : Closed source ids)
    (contains : ∀ id ∈ roots, id ∈ ids) {id : NodeId} (reached : Reaches source roots id) : id ∈ ids := by
  induction reached with
  | root member => exact contains _ member
  | @expression parent node child _ found edge ih =>
    exact closed _ ih child (by simp only [edges, found]; exact edge)
  | @statement parent node child _ found edge ih =>
    exact closed _ ih child (by simp only [edges, found]; exact edge)

/-- C4: no lambda is reached from a lambda's body. -/
def LambdaBodiesFree (source : TypedSource) : Prop :=
  ∀ id node parameters result body, source.lookupExpression? id = some node →
    node.form = .lambda parameters result body →
    ∀ child, Reaches source (body.map NodeId.statement) (.expression child) → isLambda source child = false

/-- C5: every lambda's body has the statement shape of a function body at the
lambda's result type. -/
def LambdaBodiesShaped (source : TypedSource) : Prop :=
  ∀ id node parameters result body, source.lookupExpression? id = some node →
    node.form = .lambda parameters result body → Shape source result (fun _ => True) true body

/-- A lambda's body reaches no lambda, by a closed saturated list. -/
def bodyFree (source : TypedSource) (body : List StatementId) : Bool :=
  let ids := expand source (source.nodes.length + 1) (body.map NodeId.statement)
  decide (Closed source ids) && ids.all fun
    | .expression child => !isLambda source child
    | .statement _ => true

theorem bodyFree_sound {source : TypedSource} {body : List StatementId} (free : bodyFree source body = true)
    {child : ExpressionId} (reached : Reaches source (body.map NodeId.statement) (.expression child)) :
    isLambda source child = false := by
  simp only [bodyFree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at free
  obtain ⟨closed, clear⟩ := free
  have member := closed.reaches (expand_roots source _ _) reached
  have checked := clear _ member
  simpa using checked

/-- C2′: no lambda is reached from a match arm's body or from a match's
default body. -/
def ArmFree (source : TypedSource) : Prop :=
  ∀ statement : StatementNode, Node.statement statement ∈ source.nodes → ∀ resolution,
    statement.form = .matchWith resolution →
    (∀ arm ∈ resolution.cases, ∀ child, Reaches source (arm.body.map NodeId.statement) (.expression child) →
      isLambda source child = false) ∧
    ∀ child, Reaches source ((resolution.defaultBody.getD []).map NodeId.statement) (.expression child) →
      isLambda source child = false

/-- Every arm body and default body of every match reaches no lambda, by
`bodyFree`. -/
def armsFree (source : TypedSource) : Bool :=
  source.nodes.all fun
    | .statement statement => match statement.form with
      | .matchWith resolution => resolution.cases.all (fun arm => bodyFree source arm.body) &&
          bodyFree source (resolution.defaultBody.getD [])
      | _ => true
    | .expression _ => true

theorem armsFree_sound {source : TypedSource} (free : armsFree source = true) : ArmFree source := by
  intro statement member resolution form
  have checked := List.all_eq_true.mp free _ member
  simp only [form, Bool.and_eq_true, List.all_eq_true] at checked
  exact ⟨fun arm armMember _ reached => bodyFree_sound (checked.1 arm armMember) reached,
    fun _ reached => bodyFree_sound checked.2 reached⟩

/-- The decision of C2′. -/
def armFree? (source : TypedSource) : Option (PLift (ArmFree source)) :=
  if free : armsFree source = true then some ⟨armsFree_sound free⟩ else none

/-- A Source without a `match` meets C2′. -/
theorem MatchFree.armFree {source : TypedSource} (matchFree : MatchFree source) : ArmFree source :=
  fun statement member resolution form => (matchFree statement member resolution form).elim

private def all? {α : Type} {P : α → Prop} (check : (item : α) → Option (PLift (P item))) :
    (items : List α) → Option (PLift (∀ item ∈ items, P item))
  | [] => some ⟨by intro item member; cases member⟩
  | item :: rest => do
    let ⟨head⟩ ← check item
    let ⟨tail⟩ ← all? check rest
    pure ⟨by
      intro other member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact head
      · exact tail other member⟩

/-- The conclusion of C4 and C5 at one node. -/
def LambdaNode (source : TypedSource) : Node → Prop
  | .expression node => ∀ parameters result body, node.form = .lambda parameters result body →
      (∀ child, Reaches source (body.map NodeId.statement) (.expression child) → isLambda source child = false) ∧
        Shape source result (fun _ => True) true body
  | .statement _ => True

/-- The parts of a lambda form. -/
def lambdaParts? : ExpressionForm → Option (List TypedBinder × TypeSystem.Ty × List StatementId)
  | .lambda parameters result body => some (parameters, result, body)
  | _ => none

private def lambdaNode? (source : TypedSource) : (node : Node) → Option (PLift (LambdaNode source node))
  | .statement _ => some ⟨trivial⟩
  | .expression node =>
    match parts : lambdaParts? node.form with
    | none => some ⟨by
        intro parameters result body same
        rw [same] at parts
        cases parts⟩
    | some (_, result, body) =>
      if free : bodyFree source body = true then
        match shapeWith? source result (fun _ => True) (fun _ => some ⟨trivial⟩) (source.nodes.length + 1) true
            body with
        | some ⟨shape⟩ => some ⟨by
            intro parameters' result' body' same
            rw [same] at parts
            simp only [lambdaParts?, Option.some.injEq, Prod.mk.injEq] at parts
            obtain ⟨_, rfl, rfl⟩ := parts
            exact ⟨fun _ reached => bodyFree_sound free reached, shape⟩⟩
        | none => none
      else none

/-- The decision of C4 and C5. -/
def lambdaBodies? (source : TypedSource) : Option (PLift (LambdaBodiesFree source ∧ LambdaBodiesShaped source)) := do
  let ⟨all⟩ ← all? (lambdaNode? source) source.nodes
  pure ⟨⟨fun _ _ parameters result body found form child reached =>
      ((all _ (lookupExpression?_sound found).1) parameters result body form).1 child reached,
    fun _ _ parameters result body found form =>
      ((all _ (lookupExpression?_sound found).1) parameters result body form).2⟩⟩

/-- The conclusion of C5 at one node. -/
private def ShapedNode (source : TypedSource) : Node → Prop
  | .expression node => ∀ parameters result body, node.form = .lambda parameters result body →
      Shape source result (fun _ => True) true body
  | .statement _ => True

private def shapedNode? (source : TypedSource) : (node : Node) → Option (PLift (ShapedNode source node))
  | .statement _ => some ⟨trivial⟩
  | .expression node =>
    match parts : lambdaParts? node.form with
    | none => some ⟨by
        intro parameters result body same
        rw [same] at parts
        cases parts⟩
    | some (_, result, body) =>
      match shapeWith? source result (fun _ => True) (fun _ => some ⟨trivial⟩) (source.nodes.length + 1) true
          body with
      | some ⟨shape⟩ => some ⟨by
          intro parameters' result' body' same
          rw [same] at parts
          simp only [lambdaParts?, Option.some.injEq, Prod.mk.injEq] at parts
          obtain ⟨_, rfl, rfl⟩ := parts
          exact shape⟩
      | none => none

/-- The decision of C5 alone: `lambdaBodies?`'s shape check, without C4. -/
def lambdaShapes? (source : TypedSource) : Option (PLift (LambdaBodiesShaped source)) := do
  let ⟨all⟩ ← all? (shapedNode? source) source.nodes
  pure ⟨fun _ _ parameters result body found form =>
    (all _ (lookupExpression?_sound found).1) parameters result body form⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
end

section
/-! The checks of a named row. `ClosedLambda` states that every expression the
compiler accepts for the row is a nested site or a lambda site; the sweep
`lambdaNodes?` recognizes every node of the row as one of these or as a
reference the compiler rejects, and `closedLambda` turns the sweep into
`ClosedLambda`. Since a nested site's children are nested sites, a lambda site
is never a nested site's child; with C3 it stands only at a statement child's
root. `LambdaChecks` asks the whole-row checks of a row with an accepted
lambda site, and `lambdaChecks?` decides it, from the whole-row checks or from
a Source without a lambda site. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
open Core Frontend SourceInference
open CallableIndexedNamedGeneration (Prepared)
open CellAwareInvocationAcceptedLambdaSites (LambdaSite lambdaSite?)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime)
open CellAwareInvocationAcceptedNestedCheck (Checked nested?)
open CellAwareInvocationAcceptedCallSubsetCheck (ReferenceSite referenceSite?)
open CellAwareInvocationAcceptedConversionSites (ConversionReference conversionReference?)
open CellAwareInvocationAcceptedIndirectPremises (CoversPlan)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedTerminals (children)

/-- The whole-row checks C1 to C5. -/
structure Whole (source : TypedSource) : Prop where
  copied : CopiedBinders source
  matchFree : MatchFree source
  slots : LambdaSlots source
  bodiesFree : LambdaBodiesFree source
  bodiesShaped : LambdaBodiesShaped source

/-- The decision of the whole-row checks. -/
def whole? (source : TypedSource) : Option (PLift (Whole source)) :=
  if copied : CopiedBinders source then
    if matchFree : MatchFree source then
      if slots : LambdaSlots source then
        match lambdaBodies? source with
        | some ⟨bodies⟩ => some ⟨⟨copied, matchFree, slots, bodies.1, bodies.2⟩⟩
        | none => none
      else none
    else none
  else none

/-- The whole-row checks with C2′ in place of C2: C1, C2′, C3, C4 and C5. -/
structure WholeArms (source : TypedSource) : Prop where
  copied : CopiedBinders source
  armFree : ArmFree source
  slots : LambdaSlots source
  bodiesFree : LambdaBodiesFree source
  bodiesShaped : LambdaBodiesShaped source

/-- The whole-row checks give the whole-row checks with C2′. -/
theorem Whole.arms {source : TypedSource} (checks : Whole source) : WholeArms source :=
  ⟨checks.copied, checks.matchFree.armFree, checks.slots, checks.bodiesFree, checks.bodiesShaped⟩

/-- The decision of the whole-row checks with C2′. -/
def wholeArms? (source : TypedSource) : Option (PLift (WholeArms source)) :=
  if copied : CopiedBinders source then
    match armFree? source with
    | some ⟨armFree⟩ =>
      if slots : LambdaSlots source then
        match lambdaBodies? source with
        | some ⟨bodies⟩ => some ⟨⟨copied, armFree, slots, bodies.1, bodies.2⟩⟩
        | none => none
      else none
    | none => none
  else none

/-- The whole-row checks with C2′ and without C4: C1, C2′, C3 and C5, so that a
lambda body may form closures. -/
structure WholeNested (source : TypedSource) : Prop where
  copied : CopiedBinders source
  armFree : ArmFree source
  slots : LambdaSlots source
  bodiesShaped : LambdaBodiesShaped source

/-- The whole-row checks with C2′ give the whole-row checks without C4. -/
theorem WholeArms.nested {source : TypedSource} (checks : WholeArms source) : WholeNested source :=
  ⟨checks.copied, checks.armFree, checks.slots, checks.bodiesShaped⟩

/-- The decision of the whole-row checks without C4. -/
def wholeNested? (source : TypedSource) : Option (PLift (WholeNested source)) :=
  if copied : CopiedBinders source then
    match armFree? source with
    | some ⟨armFree⟩ =>
      if slots : LambdaSlots source then
        match lambdaShapes? source with
        | some ⟨shaped⟩ => some ⟨⟨copied, armFree, slots, shaped⟩⟩
        | none => none
      else none
    | none => none
  else none

variable {checked : SourceCoreCompatibleCatalog.Checked} {prepared : Prepared checked}
  {named : SourceCoreGeneralFunctions.Function} {source : TypedSource} {called : DeclarationInstantiation → Prop}

variable {whole : SourceCoreUnifiedCompilation.Compiled} {diagnostics : SourceCoreDataPlaceFaultSites.Program}
  {code : Expr}

/-- An expression the compiler accepts for the row at a lambda site. -/
def HasLambdaSite (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) : Prop :=
  ∃ fuel scope expression lowered, children (rowIndex generation record) fuel scope expression lowered ∧
    Nonempty (LambdaSite whole.indexed named (CallableIndexedNamedGeneration.source named) expression)

/-- The whole-row checks of a row with an accepted lambda site. -/
def LambdaChecks (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) : Prop :=
  HasLambdaSite generation record → Whole (CallableIndexedNamedGeneration.source named)

/-- The whole-row checks with C2′ of a row with an accepted lambda site. -/
def LambdaChecksArms (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) : Prop :=
  HasLambdaSite generation record → WholeArms (CallableIndexedNamedGeneration.source named)

/-- The lambda checks give the lambda checks with C2′. -/
theorem LambdaChecks.arms {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized} (checks : LambdaChecks generation record) : LambdaChecksArms generation record :=
  fun site => (checks site).arms

/-- The whole-row checks without C4 of a row with an accepted lambda site. -/
def LambdaChecksNested (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) : Prop :=
  HasLambdaSite generation record → WholeNested (CallableIndexedNamedGeneration.source named)

/-- The lambda checks with C2′ give the lambda checks without C4. -/
theorem LambdaChecksArms.nested
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized} (checks : LambdaChecksArms generation record) : LambdaChecksNested generation record :=
  fun site => (checks site).nested

/-- Every expression the compiler accepts for the row is a nested site or a
lambda site. -/
def ClosedLambda [regime : IndirectRegime]
    (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) (called : DeclarationInstantiation → Prop) : Prop :=
  ∀ fuel scope expression lowered, children (rowIndex generation record) fuel scope expression lowered →
    Nested whole.indexed named (CallableIndexedNamedGeneration.source named) called expression ∨
      Nonempty (LambdaSite whole.indexed named (CallableIndexedNamedGeneration.source named) expression)

/-- No node of the Source is a lambda outside the local inventory's
initializers. -/
def candidateFree (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function)
    (source : TypedSource) : Bool :=
  source.nodes.all fun
    | .expression node => !((lambdaParts? node.form).isSome &&
        (prepared.base.locals.bindings.find? (fun binding =>
          decide (binding.caller = named.signature.key ∧ binding.initializer = node.id))).isNone)
    | .statement _ => true

theorem candidateFree_sound (free : candidateFree prepared named source = true) {id : ExpressionId}
    (site : LambdaSite prepared named source id) : False := by
  obtain ⟨member, same⟩ := lookupExpression?_sound site.found
  have checked := List.all_eq_true.mp free _ member
  simp only [site.form, lambdaParts?, Option.isSome_some, same, site.notInitializer, Option.isNone_none,
    Bool.and_self, Bool.not_true, Bool.false_eq_true] at checked

/-- The decision of the lambda checks: the whole-row checks, or no lambda site
at all. -/
def lambdaChecks? (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized) : Option (PLift (LambdaChecks generation record)) :=
  match whole? (CallableIndexedNamedGeneration.source named) with
  | some ⟨checked⟩ => some ⟨fun _ => checked⟩
  | none =>
    if free : candidateFree whole.indexed named (CallableIndexedNamedGeneration.source named) = true then
      some ⟨fun ⟨_, _, _, _, _, ⟨site⟩⟩ => (candidateFree_sound free site).elim⟩
    else none

/-- An expression node of the lambda check: a node of the nested check or a
lambda site. -/
def CheckedLambda [regime : IndirectRegime] (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function)
    (source : TypedSource) (called : DeclarationInstantiation → Prop) (id : ExpressionId) : Prop :=
  Checked prepared named source called id ∨ Nonempty (LambdaSite prepared named source id)

private def checkedLambda? [regime : IndirectRegime] (prepared : Prepared checked)
    (named : SourceCoreGeneralFunctions.Function) (source : TypedSource) (called : DeclarationInstantiation → Prop)
    [DecidablePred called] (fuel : Nat) (covers : Option (PLift (CoversPlan prepared.base.plan called)))
    (regime? : Option (PLift regime.holds)) :
    (node : Node) → Option (PLift (match node with
      | .expression node => CheckedLambda prepared named source called node.id
      | .statement _ => True))
  | .statement _ => some ⟨trivial⟩
  | .expression node =>
    match nested? prepared named source called fuel node.id covers regime? with
    | some ⟨nested⟩ => some ⟨.inl (.inl nested)⟩
    | none =>
      match referenceSite? prepared named source node.id with
      | some site => some ⟨.inl (.inr (.inl ⟨site⟩))⟩
      | none =>
        match conversionReference? prepared named source node.id with
        | some reference => some ⟨.inl (.inr (.inr ⟨reference⟩))⟩
        | none =>
          match lambdaSite? prepared named source node.id with
          | some site => some ⟨.inr ⟨site⟩⟩
          | none => none

/-- Every expression node of the Source is a node of the nested check or a
lambda site. -/
def lambdaNodes? [regime : IndirectRegime] (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function)
    (source : TypedSource) (called : DeclarationInstantiation → Prop) [DecidablePred called]
    (covers : Option (PLift (CoversPlan prepared.base.plan called)) := none)
    (regime? : Option (PLift regime.holds) := none) :
    Option (PLift (∀ id node, source.lookupExpression? id = some node →
      CheckedLambda prepared named source called id)) := do
  let ⟨all⟩ ← all? (checkedLambda? prepared named source called (source.nodes.length + 1) covers regime?)
    source.nodes
  pure ⟨by
    intro id node found
    obtain ⟨member, same⟩ := lookupExpression?_sound found
    have checked := all _ member
    simp only at checked
    exact same ▸ checked⟩

/-- A row whose every expression node passes the lambda check has every
accepted expression a nested site or a lambda site. -/
theorem closedLambda [regime : IndirectRegime]
    (generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code)
    (record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized)
    (nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
      CheckedLambda whole.indexed named (CallableIndexedNamedGeneration.source named) called id) :
    ClosedLambda generation record called := by
  intro fuel scope expression lowered generated
  obtain ⟨node, found⟩ := CellAwareInvocationAcceptedExpressions.found_of_children
    (ActualBodyInvocation.Index.named generation record :
      ActualBodyInvocation.Index whole ActualBodyInvocation.ReachedView) generated
  rcases nodes expression node found with (nested | rejected | rejected) | lambda
  · exact .inl nested
  · obtain ⟨site⟩ := rejected
    exfalso
    change SourceCoreGeneralFunctions.lowerContextualExpression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at generated
    cases fuel with
    | zero => simp [SourceCoreGeneralFunctions.lowerContextualExpression.eq_def] at generated
    | succ rootFuel =>
      rw [GeneralizedLocalInitializerCompilation.named_contextual generation record] at generated
      exact CellAwareInvocationAcceptedCallSubsetCheck.reference_rejected generation site rootFuel generated
  · obtain ⟨reference⟩ := rejected
    exfalso
    change SourceCoreGeneralFunctions.lowerContextualExpression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at generated
    cases fuel with
    | zero => simp [SourceCoreGeneralFunctions.lowerContextualExpression.eq_def] at generated
    | succ rootFuel =>
      rw [GeneralizedLocalInitializerCompilation.named_contextual generation record] at generated
      exact CellAwareInvocationAcceptedConversionSites.reference_rejected generation reference rootFuel generated
  · exact .inr lambda

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
end
