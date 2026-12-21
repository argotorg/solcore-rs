import Solcore.SourceSemantics.CoreLowering.AcceptedLambdaExpressions

/-!
# Accepted bodies: a family of rows with lambda sites

The size induction across bodies of `CellAwareInvocationAcceptedCallFamily`,
for rows whose accepted expressions are nested sites or lambda sites: each body
has its meaning at the expressions its trees reach, which the call heads, the
named application and the public call roots take.

Main declarations:
- `CellAwareInvocationAcceptedCallFamily.LambdaRow`, a row with lambda sites,
  and `Row.toLambdaRow`;
- `CellAwareInvocationAcceptedCallFamily.LambdaRowArms`, the same row with the
  whole-row checks under C2′ (`CellAwareInvocationAcceptedLambdaChecks.NodeChecksArms`),
  and `LambdaRow.arms`;
- `CellAwareInvocationAcceptedCallFamily.LambdaRowNested`, the same row with the
  whole-row checks without C4 (`CellAwareInvocationAcceptedLambdaChecks.NodeChecksNested`),
  so that its lambda bodies may form closures, and `LambdaRowArms.nested`;
- `CellAwareInvocationAcceptedCallFamily.reached`, `preserves_reached` and
  `reflects_reached`, the family induction over lambda rows;
- `CellAwarePublicAcceptedCallRoot.reached_of_family`, the reached-expression
  input of the `_reached` call roots in `AcceptedPublicRoots`.
-/

section
/-! A row whose accepted expressions are nested sites has no accepted lambda
site, as no nested site is a lambda, so its lambda checks hold and it is
closed with lambda sites. The node-level checks have their twins with C2′ in
place of C2 (`NodeChecksArms`), which the node-level checks give, and without
C4 (`NodeChecksNested`), which those give. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
open Core Frontend SourceInference
open CallableIndexedNamedGeneration (Prepared)
open CellAwareInvocationAcceptedLambdaSites (LambdaSite)
open CellAwareInvocationAcceptedNestedTrees (Nested IndirectRegime)

variable {checked : SourceCoreCompatibleCatalog.Checked} {prepared : Prepared checked}
  {named : SourceCoreGeneralFunctions.Function} {source : TypedSource} {called : DeclarationInstantiation → Prop}

/-- No nested site is a lambda: every nested site's node has a form other than
a lambda. -/
theorem Nested.not_lambda_form [regime : IndirectRegime] {id : ExpressionId}
    (nested : Nested prepared named source called id) {node : ExpressionNode}
    (found : source.lookupExpression? id = some node) {parameters : List TypedBinder} {result : TypeSystem.Ty}
    {body : List StatementId} (lambdaForm : node.form = .lambda parameters result body) : False := by
  cases nested with
  | literal nestedSite | read nestedSite | unary nestedSite | binary nestedSite | conditional nestedSite
  | group nestedSite | pair nestedSite | index nestedSite | builtinValue nestedSite =>
    have same := Option.some.inj (found.symm.trans nestedSite.found)
    have syntactic := nestedSite.form
    rw [← same, lambdaForm] at syntactic
    cases syntactic with
    | literal atomic => cases atomic
  | call nestedSite | conversion nestedSite | builtin nestedSite | tuple nestedSite | constructor nestedSite
  | namedValue nestedSite | indirect nestedSite =>
    have same := Option.some.inj (found.symm.trans nestedSite.found)
    have shaped := nestedSite.form
    rw [← same, lambdaForm] at shaped
    cases shaped
  | array nestedSite =>
    have same := Option.some.inj (found.symm.trans nestedSite.found)
    have shaped := nestedSite.shape
    rw [← nestedSite.formEq, ← same, lambdaForm] at shaped
    cases shaped
  | memrefLoad nestedSite form | memrefStore nestedSite form =>
    have same := Option.some.inj (found.symm.trans nestedSite.found)
    rw [← same, lambdaForm] at form
    cases form

/-- No nested site is a lambda site. -/
theorem Nested.not_lambda [regime : IndirectRegime] {id : ExpressionId}
    (nested : Nested prepared named source called id) (site : LambdaSite prepared named source id) : False :=
  Nested.not_lambda_form nested site.found site.form

variable {whole : SourceCoreUnifiedCompilation.Compiled} {diagnostics : SourceCoreDataPlaceFaultSites.Program}
  {code : Expr}

/-- A row whose accepted expressions are nested sites has no accepted lambda
site, so its lambda checks hold. -/
theorem LambdaChecks.of_closedNested
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized}
    (closed : CellAwareInvocationAcceptedNestedExpressions.ClosedNested generation record called) :
    LambdaChecks generation record := by
  rintro ⟨fuel, scope, expression, lowered, accepted, ⟨site⟩⟩
  exact (Nested.not_lambda (closed fuel scope expression lowered accepted) site).elim

/-- A row closed with nested sites is closed with lambda sites. -/
theorem ClosedLambda.of_closedNested
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized}
    (closed : CellAwareInvocationAcceptedNestedExpressions.ClosedNested generation record called) :
    ClosedLambda generation record called :=
  fun fuel scope expression lowered accepted => .inl (closed fuel scope expression lowered accepted)

/-- No node of the nested check is a lambda: a reference has a form other
than a lambda. -/
theorem Checked.not_lambda_form [regime : IndirectRegime] {id : ExpressionId}
    (nodeChecked : CellAwareInvocationAcceptedNestedCheck.Checked prepared named source called id)
    {node : ExpressionNode} (found : source.lookupExpression? id = some node) {parameters : List TypedBinder}
    {result : TypeSystem.Ty} {body : List StatementId} (lambdaForm : node.form = .lambda parameters result body) :
    False := by
  rcases nodeChecked with nested | reference | reference
  · exact Nested.not_lambda_form nested found lambdaForm
  all_goals
    obtain ⟨reference⟩ := reference
    have same := Option.some.inj (found.symm.trans reference.found)
    have form := lambdaForm
    rw [same, reference.form] at form
    cases form

/-- No node of the nested check is a lambda site. -/
theorem Checked.not_lambda [regime : IndirectRegime] {id : ExpressionId}
    (nodeChecked : CellAwareInvocationAcceptedNestedCheck.Checked prepared named source called id)
    (site : LambdaSite prepared named source id) : False :=
  Checked.not_lambda_form nodeChecked site.found site.form

/-- The whole-row checks of a row whose Source has a lambda site. -/
def NodeChecks (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) : Prop :=
  (∃ id, Nonempty (LambdaSite prepared named (CallableIndexedNamedGeneration.source named) id)) →
    Whole (CallableIndexedNamedGeneration.source named)

/-- The decision of the node-level checks: the whole-row checks, or no lambda
site at all. -/
def nodeChecks? (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) :
    Option (PLift (NodeChecks prepared named)) :=
  match whole? (CallableIndexedNamedGeneration.source named) with
  | some ⟨checks⟩ => some ⟨fun _ => checks⟩
  | none =>
    if free : candidateFree prepared named (CallableIndexedNamedGeneration.source named) = true then
      some ⟨fun ⟨_, ⟨site⟩⟩ => (candidateFree_sound free site).elim⟩
    else none

/-- The node-level checks give a row's lambda checks. -/
theorem NodeChecks.lambdaChecks
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized}
    (checks : NodeChecks whole.indexed named) : LambdaChecks generation record :=
  fun ⟨_, _, id, _, _, site⟩ => checks ⟨id, site⟩

/-- The whole-row checks with C2′ in place of C2 of a row whose Source has a
lambda site. -/
def NodeChecksArms (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) : Prop :=
  (∃ id, Nonempty (LambdaSite prepared named (CallableIndexedNamedGeneration.source named) id)) →
    WholeArms (CallableIndexedNamedGeneration.source named)

/-- The decision of the node-level checks with C2′: the whole-row checks with
C2′, or no lambda site at all. -/
def nodeChecksArms? (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) :
    Option (PLift (NodeChecksArms prepared named)) :=
  match wholeArms? (CallableIndexedNamedGeneration.source named) with
  | some ⟨checks⟩ => some ⟨fun _ => checks⟩
  | none =>
    if free : candidateFree prepared named (CallableIndexedNamedGeneration.source named) = true then
      some ⟨fun ⟨_, ⟨site⟩⟩ => (candidateFree_sound free site).elim⟩
    else none

/-- The node-level checks give the node-level checks with C2′. -/
theorem NodeChecks.arms (checks : NodeChecks prepared named) : NodeChecksArms prepared named :=
  fun site => (checks site).arms

/-- The node-level checks with C2′ give a row's lambda checks with C2′. -/
theorem NodeChecksArms.lambdaChecks
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized}
    (checks : NodeChecksArms whole.indexed named) : LambdaChecksArms generation record :=
  fun ⟨_, _, id, _, _, site⟩ => checks ⟨id, site⟩

/-- The whole-row checks without C4 of a row whose Source has a lambda site. -/
def NodeChecksNested (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) : Prop :=
  (∃ id, Nonempty (LambdaSite prepared named (CallableIndexedNamedGeneration.source named) id)) →
    WholeNested (CallableIndexedNamedGeneration.source named)

/-- The decision of the node-level checks without C4: the whole-row checks
without C4, or no lambda site at all. -/
def nodeChecksNested? (prepared : Prepared checked) (named : SourceCoreGeneralFunctions.Function) :
    Option (PLift (NodeChecksNested prepared named)) :=
  match wholeNested? (CallableIndexedNamedGeneration.source named) with
  | some ⟨checks⟩ => some ⟨fun _ => checks⟩
  | none =>
    if free : candidateFree prepared named (CallableIndexedNamedGeneration.source named) = true then
      some ⟨fun ⟨_, ⟨site⟩⟩ => (candidateFree_sound free site).elim⟩
    else none

/-- The node-level checks with C2′ give the node-level checks without C4. -/
theorem NodeChecksArms.nested (checks : NodeChecksArms prepared named) : NodeChecksNested prepared named :=
  fun site => (checks site).nested

/-- The node-level checks without C4 give a row's lambda checks without C4. -/
theorem NodeChecksNested.lambdaChecks
    {generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code}
    {record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key =
      .ok named.specialized}
    (checks : NodeChecksNested whole.indexed named) : LambdaChecksNested generation record :=
  fun ⟨_, _, id, _, _, site⟩ => checks ⟨id, site⟩

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedLambdaChecks
end

section
/-! The size induction across bodies for a family of rows with lambda sites:
a row as `Row` has it, closed with nested sites or lambda sites and with the
lambda checks in place of its nested closure (`LambdaRow`). The induction is
`expressions`' at the reached expressions: a body's meaning comes from
`CellAwareInvocationAcceptedNestedExpressions.reached_expressions`, its callees'
applications from the named application at the meaning of their bodies below
the grade, and an indirect callee's from the same applications at the root
model. A row under C2′ (`LambdaRowArms`) has the same receipts with the
whole-row checks under C2′, which every lambda row gives (`LambdaRow.arms`),
and a row without C4 (`LambdaRowNested`) has them with the whole-row checks
without C4, which every row under C2′ gives (`LambdaRowArms.nested`); the row
facts are proved for the last and follow for the others. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header Key OwnedKey)
open CellAwareInvocationAcceptedNamedInvocation (rowIndex)
open CellAwareInvocationAcceptedNestedTrees (IndirectRegime)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (Key whole (Program.ofChecked whole.sourceProgram))}

/-- The receipts of one family row with lambda sites: a `Row` whose nested
closure is the sweep of its expression nodes, each a nested site at the
regime's indirect sites, a rejected reference or a lambda site, with the
whole-row checks when its Source has a lambda site. -/
structure LambdaRow [regime : IndirectRegime] (called : DeclarationInstantiation → Prop)
    (header : Header whole (Program.ofChecked whole.sourceProgram)) where
  named : SourceCoreGeneralFunctions.Function
  diagnostics : SourceCoreDataPlaceFaultSites.Program
  code : Expr
  generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code
  record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key = .ok named.specialized
  sameNamed : header.named = named
  sameLayouts : header.layouts = whole.indexed.layouts
  sameGlobals : header.globals = whole.indexed.base.globals.length
  sameBindings : header.bindings = named.inputs
  sameBody : header.body = generation.body
  sameSolved : header.solved = named.specialized.function.solvedRequirements
  projection : whole.compatible.checked.catalog.project header.function.resultType = .ok named.signature.resultType
  issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics
  assignments : ∃ first, SourceCoreAssignmentFaultSites.prepare (CallableIndexedNamedGeneration.source named) first =
    .ok generation.own.assignments
  body : AcceptedNamedBodyFlow.Body (rowIndex generation record).policy (rowIndex generation record).fuel
    (rowIndex generation record).compilerSource (rowIndex generation record).scope
    (rowIndex generation record).statements (rowIndex generation record).result
    (rowIndex generation record).reasonAt (rowIndex generation record).fellThrough
    (rowIndex generation record).escaped (rowIndex generation record).body
  covered : CellAwareInvocationAcceptedFlow.Covered (rowIndex generation record).source header.function.resultType
    (CellAwareInvocationAcceptedMatches.Admitted (rowIndex generation record))
    (CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True) (rowIndex generation record))
    body.tree
  native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) header)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions
  issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key)
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda whole.indexed named
      (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecks whole.indexed named
  ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation record
  valuePorts : CellAwareInvocationAcceptedNestedTrees.NamedValuesOf whole.indexed.base.plan named.signature.key →
    CellAwareNamedValuePorts.ValuePorts generation headers
  bodyScope : Staging.Recursive.Scope
  bodySelected : (SelectedCompilationPhysicalProgramSupport.stages whole).Closure header.function bodyScope

/-- The receipts of one family row with lambda sites under C2′: a `LambdaRow`
whose whole-row checks have C2′ in place of C2, so that its Source may hold a
match whose arm bodies and default body reach no lambda. -/
structure LambdaRowArms [regime : IndirectRegime] (called : DeclarationInstantiation → Prop)
    (header : Header whole (Program.ofChecked whole.sourceProgram)) where
  named : SourceCoreGeneralFunctions.Function
  diagnostics : SourceCoreDataPlaceFaultSites.Program
  code : Expr
  generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code
  record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key = .ok named.specialized
  sameNamed : header.named = named
  sameLayouts : header.layouts = whole.indexed.layouts
  sameGlobals : header.globals = whole.indexed.base.globals.length
  sameBindings : header.bindings = named.inputs
  sameBody : header.body = generation.body
  sameSolved : header.solved = named.specialized.function.solvedRequirements
  projection : whole.compatible.checked.catalog.project header.function.resultType = .ok named.signature.resultType
  issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics
  assignments : ∃ first, SourceCoreAssignmentFaultSites.prepare (CallableIndexedNamedGeneration.source named) first =
    .ok generation.own.assignments
  body : AcceptedNamedBodyFlow.Body (rowIndex generation record).policy (rowIndex generation record).fuel
    (rowIndex generation record).compilerSource (rowIndex generation record).scope
    (rowIndex generation record).statements (rowIndex generation record).result
    (rowIndex generation record).reasonAt (rowIndex generation record).fellThrough
    (rowIndex generation record).escaped (rowIndex generation record).body
  covered : CellAwareInvocationAcceptedFlow.Covered (rowIndex generation record).source header.function.resultType
    (CellAwareInvocationAcceptedMatches.Admitted (rowIndex generation record))
    (CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True) (rowIndex generation record))
    body.tree
  native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) header)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions
  issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key)
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda whole.indexed named
      (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecksArms whole.indexed named
  ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation record
  valuePorts : CellAwareInvocationAcceptedNestedTrees.NamedValuesOf whole.indexed.base.plan named.signature.key →
    CellAwareNamedValuePorts.ValuePorts generation headers
  bodyScope : Staging.Recursive.Scope
  bodySelected : (SelectedCompilationPhysicalProgramSupport.stages whole).Closure header.function bodyScope

/-- The receipts of one family row with lambda sites without C4: a
`LambdaRowArms` whose whole-row checks lack C4, so that its lambda bodies may
form closures. -/
structure LambdaRowNested [regime : IndirectRegime] (called : DeclarationInstantiation → Prop)
    (header : Header whole (Program.ofChecked whole.sourceProgram)) where
  named : SourceCoreGeneralFunctions.Function
  diagnostics : SourceCoreDataPlaceFaultSites.Program
  code : Expr
  generation : CallableIndexedNamedGeneration.Compilation whole.indexed named diagnostics code
  record : SourceCompilationPlan.exactSpecialization whole.indexed.base.plan named.signature.key = .ok named.specialized
  sameNamed : header.named = named
  sameLayouts : header.layouts = whole.indexed.layouts
  sameGlobals : header.globals = whole.indexed.base.globals.length
  sameBindings : header.bindings = named.inputs
  sameBody : header.body = generation.body
  sameSolved : header.solved = named.specialized.function.solvedRequirements
  projection : whole.compatible.checked.catalog.project header.function.resultType = .ok named.signature.resultType
  issued : CallableIndexedOwnedContextualLambdaIssuedRecipes.IssuedAt whole.indexed diagnostics
  assignments : ∃ first, SourceCoreAssignmentFaultSites.prepare (CallableIndexedNamedGeneration.source named) first =
    .ok generation.own.assignments
  body : AcceptedNamedBodyFlow.Body (rowIndex generation record).policy (rowIndex generation record).fuel
    (rowIndex generation record).compilerSource (rowIndex generation record).scope
    (rowIndex generation record).statements (rowIndex generation record).result
    (rowIndex generation record).reasonAt (rowIndex generation record).fellThrough
    (rowIndex generation record).escaped (rowIndex generation record).body
  covered : CellAwareInvocationAcceptedFlow.Covered (rowIndex generation record).source header.function.resultType
    (CellAwareInvocationAcceptedMatches.Admitted (rowIndex generation record))
    (CellAwareInvocationAcceptedInputs.Generalized (attachment := fun _ _ _ => True) (rowIndex generation record))
    body.tree
  native : ∃ nativeType, HasType (SourceCoreLocalCell.coreContext (rowIndex generation record).scope ++
      RecursiveNamedLambdaFormationHeads.nativePrefix (values := .initial whole.compatible.checked) header)
    (rowIndex generation record).body nativeType whole.indexed.layouts.definitions
  issuer : CellAwareNamedDiagnosticIssuer.Named whole.indexed named (diagnostics.reasonAt named.signature.key)
  nodes : ∀ id node, (CallableIndexedNamedGeneration.source named).lookupExpression? id = some node →
    CellAwareInvocationAcceptedLambdaChecks.CheckedLambda whole.indexed named
      (CallableIndexedNamedGeneration.source named) called id
  lambdas : CellAwareInvocationAcceptedLambdaChecks.NodeChecksNested whole.indexed named
  ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) generation record
  valuePorts : CellAwareInvocationAcceptedNestedTrees.NamedValuesOf whole.indexed.base.plan named.signature.key →
    CellAwareNamedValuePorts.ValuePorts generation headers
  bodyScope : Staging.Recursive.Scope
  bodySelected : (SelectedCompilationPhysicalProgramSupport.stages whole).Closure header.function bodyScope

/-- A lambda row is a lambda row under C2′. -/
def LambdaRow.arms [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) : LambdaRowArms (headers := headers) called header :=
  { row with lambdas := row.lambdas.arms }

/-- A lambda row under C2′ is a lambda row without C4. -/
def LambdaRowArms.nested [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowArms (headers := headers) called header) : LambdaRowNested (headers := headers) called header :=
  { row with lambdas := row.lambdas.nested }

/-- The accepted expressions of a lambda row without C4 are nested sites or
lambda sites. -/
theorem LambdaRowNested.closed [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowNested (headers := headers) called header) :
    CellAwareInvocationAcceptedLambdaChecks.ClosedLambda row.generation row.record called :=
  CellAwareInvocationAcceptedLambdaChecks.closedLambda row.generation row.record row.nodes

/-- The Source inputs of a lambda row without C4 are its named inputs' binders. -/
theorem LambdaRowNested.sourceInputs [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowNested (headers := headers) called header) :
    (CallableIndexedNamedGeneration.source row.named).inputs = row.named.inputs.map Prod.fst := by
  have inputs := header.inputs
  rw [header.agreement.source, row.sameNamed, row.sameBindings] at inputs
  exact inputs

/-- A closure an accepted lambda site of the header of a lambda row without C4
formed has the row's issued diagnostics: the base and the places of both are
the program's issued ones, so the leaf's compilation has the row's fault-site
function. -/
theorem LambdaRowNested.tie [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowNested (headers := headers) called header) {function : Dynamic.Closure}
    {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header) :
    site.diagnostics.base = row.diagnostics.base ∧ site.diagnostics.places = row.diagnostics.places ∧
      site.generation.own = row.generation.own ∧
      site.diagnostics.reasonAt site.caller.named.signature.key = row.diagnostics.reasonAt row.named.signature.key := by
  obtain ⟨issued, present, base, places⟩ := site.issued
  obtain ⟨rowIssued, rowPresent, rowBase, rowPlaces⟩ := row.issued
  cases Option.some.inj (present.symm.trans rowPresent)
  obtain ⟨reasonIssued, reasonPresent, reasonEq, _⟩ := site.issuer
  obtain ⟨rowReasonIssued, rowReasonPresent, rowReasonEq, _⟩ := row.issuer
  cases Option.some.inj (reasonPresent.symm.trans rowReasonPresent)
  have sameBase := base.trans rowBase.symm
  have key : site.caller.named.signature.key = row.named.signature.key := by rw [same, row.sameNamed]
  refine ⟨sameBase, places.trans rowPlaces.symm, ?_, by rw [reasonEq, rowReasonEq, key]⟩
  have siteOwn := site.generation.diagnostic
  rw [sameBase, key] at siteOwn
  exact Option.some.inj (siteOwn.symm.trans row.generation.diagnostic)

/-- The accepted expressions of a lambda row under C2′ are nested sites or
lambda sites. -/
theorem LambdaRowArms.closed [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowArms (headers := headers) called header) :
    CellAwareInvocationAcceptedLambdaChecks.ClosedLambda row.generation row.record called :=
  row.nested.closed

/-- The Source inputs of a lambda row under C2′ are its named inputs' binders. -/
theorem LambdaRowArms.sourceInputs [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowArms (headers := headers) called header) :
    (CallableIndexedNamedGeneration.source row.named).inputs = row.named.inputs.map Prod.fst := by
  exact row.nested.sourceInputs

/-- A closure an accepted lambda site of the header of a lambda row under C2′
formed has the row's issued diagnostics: the base and the places of both are
the program's issued ones, so the leaf's compilation has the row's fault-site
function. -/
theorem LambdaRowArms.tie [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRowArms (headers := headers) called header) {function : Dynamic.Closure}
    {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header) :
    site.diagnostics.base = row.diagnostics.base ∧ site.diagnostics.places = row.diagnostics.places ∧
      site.generation.own = row.generation.own ∧
      site.diagnostics.reasonAt site.caller.named.signature.key = row.diagnostics.reasonAt row.named.signature.key := by
  exact row.nested.tie site same

/-- A row whose expression nodes pass the nested check is a row with lambda
sites: none of its nodes is a lambda site. -/
def Row.toLambdaRow {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)} (row : Row (headers := headers) called header)
    (nodes : ∀ id node, (CallableIndexedNamedGeneration.source row.named).lookupExpression? id = some node →
      CellAwareInvocationAcceptedNestedCheck.Checked whole.indexed row.named
        (CallableIndexedNamedGeneration.source row.named) called id) :
    LambdaRow (headers := headers) called header :=
  { row with
    nodes := fun id node found => .inl (nodes id node found)
    lambdas := fun ⟨id, ⟨site⟩⟩ =>
      (CellAwareInvocationAcceptedLambdaChecks.Checked.not_lambda (nodes id site.node site.found) site).elim }

/-- A lambda row's accepted expressions are nested sites or lambda sites. -/
theorem LambdaRow.closed [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) :
    CellAwareInvocationAcceptedLambdaChecks.ClosedLambda row.generation row.record called :=
  row.arms.closed

/-- The Source inputs of a lambda row are its named inputs' binders. -/
theorem LambdaRow.sourceInputs [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) :
    (CallableIndexedNamedGeneration.source row.named).inputs = row.named.inputs.map Prod.fst := by
  exact row.arms.sourceInputs

/-- A closure an accepted lambda site of a lambda row's header formed has the
row's issued diagnostics: the base and the places of both are the program's
issued ones, so the leaf's compilation has the row's fault-site function. -/
theorem LambdaRow.tie [regime : IndirectRegime] {called : DeclarationInstantiation → Prop}
    {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) {function : Dynamic.Closure}
    {scope : SourceCoreLocalCell.Scope} {administrative : Core.Context}
    {code : CallableIndexedLambdaValues.Code whole.indexed function scope administrative}
    (site : CellAwarePhysicalFunctionOrigins.AcceptedCode code) (same : site.caller = header) :
    site.diagnostics.base = row.diagnostics.base ∧ site.diagnostics.places = row.diagnostics.places ∧
      site.generation.own = row.generation.own ∧
      site.diagnostics.reasonAt site.caller.named.signature.key = row.diagnostics.reasonAt row.named.signature.key := by
  exact row.arms.tie site same

variable {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (profile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  (support : SelectedCompilationNamedSupport.Support whole)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)
  (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
  {called : DeclarationInstantiation → Prop}
  (rows : ∀ header, header ∈ headers → called header.instantiation → LambdaRow (headers := headers) called header)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults profile
local notation "model" =>
  CompatibleAmbientHeap.payloadModel whole.compatible.checked completion.result.context.registry rootFunctions
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

private theorem lambda_row_source {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) {child : Staging.Recursive.Scope}
    (selected : (stages).Closure header.function child) :
    child.source = (rowIndex row.generation row.record).source := by
  show child.source = CallableIndexedNamedGeneration.source row.named
  rw [← row.sameNamed]
  exact ((SelectedCompilationPhysicalProgramSupport.stages whole).source selected).trans header.agreement.source

include support in
private theorem lambda_row_unique {header : Header whole (Program.ofChecked whole.sourceProgram)}
    (row : LambdaRow (headers := headers) called header) :
    NodeOccurrencesUnique (CallableIndexedNamedGeneration.source row.named) := by
  obtain ⟨_facts, certificate⟩ := support.certified header
  have functionUnique : NodeOccurrencesUnique header.function.source := by
    rw [header.frame.source]
    exact certificate.graph_closed.wellFormed.nodeOccurrencesUnique
  rw [← row.sameNamed]
  simpa only [CallableIndexedNamedGeneration.source, header.agreement.source] using functionUnique

include profile receiver support artifact checked wellFormed rows in
/-- Every body of a family of lambda rows has its reached-expression meaning
on the slot-retaining protocol at every grade, for every owner key with
physical locations and every registry scope of its function. -/
theorem reached (size : Nat) :
    ∀ header (member : header ∈ headers) (admitted : called header.instantiation) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (rowIndex (rows header member admitted).generation (rows header member admitted).record) stages child faults
        size := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro header member admitted owner keyPhysical child selected
    have applications : ∀ callee, callee ∈ headers → called callee.instantiation →
        CellAwareInvocationAcceptedDirectCalls.PreservesBelow (attachment := fun _ _ _ => True)
          (headers := headers) (keys := keys) model stages faults callee size ∧
        CellAwareInvocationAcceptedDirectCalls.ReflectsBelow (attachment := fun _ _ _ => True)
          (headers := headers) (keys := keys) model stages faults callee size := by
      intro callee calleeMember calleeAdmitted
      let row := rows callee calleeMember calleeAdmitted
      refine ⟨fun smaller less => ?_, fun smaller less => ?_⟩
      · exact CellAwareInvocationAcceptedNamedApplication.preserves profile receiver callee row.generation row.record
          row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
          support row.issued row.assignments artifact checked row.body row.covered row.native wellFormed smaller
          (fun calleeOwner calleeKey _ calleeSelected =>
            ih smaller less callee calleeMember calleeAdmitted calleeOwner calleeKey calleeSelected)
      · exact CellAwareInvocationAcceptedNamedApplication.reflects profile receiver callee row.generation row.record
          row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
          support row.issued row.assignments artifact checked row.body row.covered row.native smaller row.bodySelected
          (fun calleeOwner calleeKey _ calleeSelected =>
            ih smaller less callee calleeMember calleeAdmitted calleeOwner calleeKey calleeSelected)
    let row := rows header member admitted
    have sizes : ∀ callee, callee ∈ headers → called callee.instantiation →
        callee.globals = whole.indexed.base.globals.length :=
      fun callee calleeMember calleeAdmitted => (rows callee calleeMember calleeAdmitted).sameGlobals
    exact CellAwareInvocationAcceptedNestedExpressions.reached_expressions row.generation row.record called
      row.closed row.lambdas.lambdaChecks header row.sameNamed member row.issued row.issuer row.sourceInputs
      row.native profile owner
      keyPhysical stages child faults size (lambda_row_source row selected) completion.result.extension
      (CellAwareInvocationAcceptedNamedInvocation.reads row.generation row.record row.issuer receiver
        (lambda_row_unique support row))
      (CellAwareInvocationAcceptedNestedBounds.missingDefaults row.issuer row.record (lambda_row_source row selected)
        ((lambda_row_source row selected) ▸ lambda_row_unique support row) receiver rootFunctions)
      support.registryBodies wellFormed row.ports applications row.valuePorts
      (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
      (fun issued => guard_frame artifact checked wellFormed header selected (row.sameNamed ▸ issued))
      (fun plan either _grade below => CellAwareInvocationAcceptedIndirectLeaves.preserves_application profile
        stages faults owner keyPhysical wellFormed (either.resolve_right fun impossible => impossible) plan sizes
        below)
      (fun plan either _grade below => CellAwareInvocationAcceptedIndirectLeaves.reflects_application profile
        stages faults owner keyPhysical wellFormed (either.resolve_right fun impossible => impossible) plan sizes
        below)

include profile receiver support artifact checked wellFormed rows in
/-- The direct-call head's application input holds for every admitted header
of a family of lambda rows at every Source grade. -/
theorem preserves_reached (header : Header whole (Program.ofChecked whole.sourceProgram)) (member : header ∈ headers)
    (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.PreservesAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  let row := rows header member admitted
  CellAwareInvocationAcceptedNamedApplication.preserves profile receiver header row.generation row.record
    row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
    support row.issued row.assignments artifact checked row.body row.covered row.native wellFormed size
    (fun owner keyPhysical _ selected =>
      reached profile receiver support artifact checked wellFormed rows size header member admitted owner
        keyPhysical selected)

include profile receiver support artifact checked wellFormed rows in
/-- The direct-call head's native application input holds for every admitted
header of a family of lambda rows at every native grade. -/
theorem reflects_reached (header : Header whole (Program.ofChecked whole.sourceProgram)) (member : header ∈ headers)
    (admitted : called header.instantiation) (size : Nat) :
    CellAwareInvocationAcceptedDirectCalls.ReflectsAt (attachment := fun _ _ _ => True) (headers := headers)
      (keys := keys) model stages faults header size :=
  let row := rows header member admitted
  CellAwareInvocationAcceptedNamedApplication.reflects profile receiver header row.generation row.record
    row.sameNamed row.sameLayouts row.sameGlobals row.sameBindings row.sameBody row.sameSolved row.projection
    support row.issued row.assignments artifact checked row.body row.covered row.native size row.bodySelected
    (fun owner keyPhysical _ selected =>
      reached profile receiver support artifact checked wellFormed rows size header member admitted owner
        keyPhysical selected)

end Solcore.SourceSemantics.CoreLowering.CellAwareInvocationAcceptedCallFamily
end

section
/-! The reached-expression input of the call roots' `_reached` twins in
`AcceptedPublicRoots`, for a root row whose accepted expressions are nested
sites or lambda sites that call only the admitted instantiations of a family
of lambda rows, as `expressions_of_family` gives the accepted-expression input
for a row of nested sites. The root row's lambda sites need its header among
the headers and its native body typing, from the root's selection. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Solcore.SourceSemantics.CoreLowering.CellAwarePublicAcceptedCallRoot
open Core Frontend SourceInference GeneralHeap ReadOnly CompatiblePayload CoreProof
open CallableIndexedOwnedFunctionState
open CallableIndexedOwnedFunctionValues (Header OwnedKey)
open CellAwareInvocationAcceptedNamedHeaders (index)

variable {whole : SourceCoreUnifiedCompilation.Compiled}
  {headers : List (Header whole (Program.ofChecked whole.sourceProgram))}
  {keys : List (CallableIndexedOwnedFunctionValues.Key whole (Program.ofChecked whole.sourceProgram))}
  {bodyRegistry : SourceCoreRawMetadata.Registry} {semanticFaults : FunctionCalls.FaultRep}
  (callableProfile : whole.compatible.checked.catalog.callableContracts = true)
  {completion : CallableIndexedOwnedPublicFaultReceivers.Receiver whole.indexed}
  (receiver : CallableIndexedOwnedPublicFaultReceiverTables.IssuedAt whole.indexed completion.entry
    completion.result.context.registry completion.result.extension completion.result.diagnostics)
  {row : SourceSpecialization.SpecializedFunction}
  (prepared : RecursiveNamedPublicSpecializationMeaning.Prepared whole row)
  {instantiation : DeclarationInstantiation}
  {header : Header whole (Program.ofChecked whole.sourceProgram)}
  (aligned : RecursiveNamedPreparedHeaders.Prepared.HeaderAt prepared instantiation header)
  {recipe : SourceCoreIndexedSession.Recipe}
  (ready : SourceCoreIndexedSession.Recipe.prepare whole = .ok recipe)
  (diagnostic : CallableIndexedOwnedPublicDiagnosticReceipts.Receipt prepared)
  (support : SelectedCompilationNamedSupport.Support whole)
  {root : SourceCoreIndexedSession.Root whole}
  (selected : RecursiveNamedPublicRootMeaning.RootSelection
    (values := .initial whole.compatible.checked)
    (ambient := CallableIndexedAmbient.ambientDefinitions whole.indexed)
    (program := Program.ofChecked whole.sourceProgram) headers root header)
  {workspace : Workspace.RawWorkspace} {checkFuel : Nat} {sourceCompiled : SourceCoreCompiler.Compiled}
  (artifact : sourceCompiled.artifact? = some whole)
  (checked : checkProgram workspace checkFuel = .ok sourceCompiled.program)

local notation "rootFunctions" =>
  CellAwarePhysicalFunctionOrigins.functions headers keys bodyRegistry semanticFaults callableProfile
local notation "stages" => SelectedCompilationPhysicalProgramSupport.stages whole
local notation "faults" => CallableIndexedOwnedPublicDecodedStagedCallFaults.faults completion.result.diagnostics

include callableProfile receiver aligned ready diagnostic support selected artifact checked in
/-- The reached-expression input of the `_reached` call roots at every grade,
for a root row whose accepted expressions are nested sites or lambda sites that
call only the admitted instantiations of a family of lambda rows. The row
itself need not be admitted. -/
theorem reached_of_family {called : DeclarationInstantiation → Prop}
    (closed : CellAwareInvocationAcceptedLambdaChecks.ClosedLambda prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called)
    (lambdas : CellAwareInvocationAcceptedLambdaChecks.LambdaChecks prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (ports : CellAwareInvocationAcceptedCallExpressions.Ports (headers := headers) prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned))
    (valuePorts : CellAwareInvocationAcceptedNestedTrees.NamedValuesOf whole.indexed.base.plan
      prepared.named.signature.key → CellAwareNamedValuePorts.ValuePorts prepared.compilation headers)
    (wellFormed : ProgramWellFormed (Program.ofChecked whole.sourceProgram))
    (rows : ∀ callee, callee ∈ headers → called callee.instantiation →
      CellAwareInvocationAcceptedCallFamily.LambdaRow (headers := headers) called callee) :
    ∀ (size : Nat) (owner : OwnedKey keys)
      (keyPhysical : CallableIndexedOwnedNamedPhysicalCaptures.KeyPhysical owner.key headers)
      {child : Staging.Recursive.Scope}, (stages).Closure header.function child →
      CellAwareInvocationAcceptedInputs.ReachedExpressions (attachment := fun _ _ _ => True)
        (receiving := completion.result.context.registry) (functions := rootFunctions)
        (CallableIndexedOwnedPhysicalCanonicalState.ordinaryCaller owner 1 keyPhysical.locations).forgetSlots
        (index prepared aligned) stages child faults size := by
  haveI := CallableIndexedOwnedPublicDecodedStagedCallFaults.tokens
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  haveI := CellAwareInvocationAcceptedConversionFaults.dirtyToken
    (CallableIndexedOwnedReceivingPreparedShapeInterpretations.issued_panicFree whole receiver)
  intro size owner keyPhysical child selectedChild
  have issuer := CellAwareNamedDiagnosticIssuer.of_prepared prepared diagnostic aligned
  rw [aligned.reasonAt, aligned.named] at issuer
  obtain ⟨_facts, certificate⟩ := support.certified header
  have functionUnique : NodeOccurrencesUnique header.function.source := by
    rw [header.frame.source]
    exact certificate.graph_closed.wellFormed.nodeOccurrencesUnique
  have unique : NodeOccurrencesUnique (CallableIndexedNamedGeneration.source prepared.named) := by
    rw [← aligned.named]
    simpa only [CallableIndexedNamedGeneration.source, header.agreement.source] using functionUnique
  have sizes : ∀ callee, callee ∈ headers → called callee.instantiation →
      callee.globals = whole.indexed.base.globals.length :=
    fun callee member admitted => (rows callee member admitted).sameGlobals
  have sourceEq : child.source = (index prepared aligned).source := by
    show child.source = CallableIndexedNamedGeneration.source prepared.named
    rw [← aligned.named]
    exact ((SelectedCompilationPhysicalProgramSupport.stages whole).source selectedChild).trans header.agreement.source
  have inputs : (CallableIndexedNamedGeneration.source prepared.named).inputs =
      prepared.named.inputs.map Prod.fst := by
    have headerInputs := header.inputs
    rw [header.agreement.source, aligned.named, aligned.bindings] at headerInputs
    exact headerInputs
  obtain ⟨_entry, entryMember, _shape, _first⟩ := selected.2
  obtain ⟨_source, _signatures, _typing, _projection, native⟩ :=
    CellAwareInvocationAcceptedNamedHeaders.static_inputs prepared aligned ready entryMember (support.certified header)
  exact CellAwareInvocationAcceptedNestedExpressions.reached_expressions prepared.compilation
    (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) called closed lambdas header aligned.named
    selected.member (CallableIndexedOwnedIssuedAssignmentRecipes.of_prepared prepared diagnostic) issuer inputs native
    callableProfile owner keyPhysical stages child faults size sourceEq completion.result.extension
    (CellAwareInvocationAcceptedNamedInvocation.reads prepared.compilation
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) issuer receiver unique)
    (CellAwareInvocationAcceptedNestedBounds.missingDefaults issuer
      (CellAwareInvocationAcceptedNamedHeaders.record prepared aligned) sourceEq (sourceEq ▸ unique) receiver
      rootFunctions)
    support.registryBodies wellFormed ports
    (fun callee member admitted =>
      ⟨fun smaller _ => CellAwareInvocationAcceptedCallFamily.preserves_reached callableProfile receiver support
          artifact checked wellFormed rows callee member admitted smaller,
        fun smaller _ => CellAwareInvocationAcceptedCallFamily.reflects_reached callableProfile receiver support
          artifact checked wellFormed rows callee member admitted smaller⟩)
    valuePorts (CellAwareInvocationAcceptedNestedBounds.indirectFaults receiver child)
    (fun issued => CellAwareInvocationAcceptedCallFamily.guard_frame artifact checked wellFormed header selectedChild
      (aligned.named ▸ issued))
    (fun plan either _grade below => CellAwareInvocationAcceptedIndirectLeaves.preserves_application
      callableProfile stages faults owner keyPhysical wellFormed (either.resolve_right fun impossible => impossible)
      plan sizes below)
    (fun plan either _grade below => CellAwareInvocationAcceptedIndirectLeaves.reflects_application
      callableProfile stages faults owner keyPhysical wellFormed (either.resolve_right fun impossible => impossible)
      plan sizes below)

end Solcore.SourceSemantics.CoreLowering.CellAwarePublicAcceptedCallRoot
end
