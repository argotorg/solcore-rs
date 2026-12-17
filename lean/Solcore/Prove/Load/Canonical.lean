import Solcore.Prove.Load.Fragment
import Solcore.Prove.Load.DeclaredOrder

/-! A checked body's occurrence forest in the order exposed to proofs. -/

set_option autoImplicit false

namespace Solcore.Prove.Load
open Frontend Frontend.SourceInference SourceSemantics

/-- The local changes of coordinates for a single body. Declaration identities and the
meaning of evidence are shared with the original program. -/
structure BodyRenaming where
  occurrences : Std.HashMap Nat Nat
  requirements : Std.HashMap Nat Nat
  locals : Std.HashMap Nat Nat
  monoLocals : List Resolved.LocalId
  functionName : Resolved.DeclarationId → Option String
  /-- A function's type parameters in declared order: an instantiation of it lists its
  substitution in that order (`declaredOrder`). -/
  parameters : Resolved.DeclarationId → Option (List TypeSystem.TypeParameterId) := fun _ => none

namespace BodyRenaming

-- Entries are numbered below the table size. Keep any unlisted reference distinct
-- and outside that range, so renaming cannot turn a dangling reference into a hit.
def occurrence (r : BodyRenaming) (id : OccurrenceId) : OccurrenceId :=
  { id with index := r.occurrences[id.index]?.getD (r.occurrences.size + id.index) }
def expr (r : BodyRenaming) (id : ExpressionId) : ExpressionId := ⟨r.occurrence id.occurrence⟩
def stmt (r : BodyRenaming) (id : StatementId) : StatementId := ⟨r.occurrence id.occurrence⟩
def nodeId (r : BodyRenaming) : NodeId → NodeId
  | .expression e => .expression (r.expr e)
  | .statement s => .statement (r.stmt s)
def req (r : BodyRenaming) (id : RequirementId) : RequirementId :=
  ⟨r.requirements[id.index]?.getD (r.requirements.size + id.index)⟩
def localId (r : BodyRenaming) (id : Resolved.LocalId) : Resolved.LocalId :=
  { id with binderIndex := r.locals[id.binderIndex]?.getD (r.locals.size + id.binderIndex) }

def instantiation (r : BodyRenaming) (f : DeclarationInstantiation) : DeclarationInstantiation :=
  match r.parameters f.declaration with
  | some parameters => { f with parameterSubstitution := declaredOrder parameters f.parameterSubstitution }
  | none => f

def binder (r : BodyRenaming) (b : TypedBinder) : TypedBinder :=
  { b with id := r.localId b.id, span := none, schemeRequirements :=
      b.schemeRequirements.map fun q => { q with templateRequirement := r.req q.templateRequirement } }

/-- SAIL prints numeric literals in decimal. Decode the source spelling independently
of the resolution so an inconsistent spelling cannot become a successful literal. -/
private def publicLiteral (s : Syntax.CoreLiteralValue) : Syntax.CoreLiteralValue :=
  match numericLiteralValue? s with
  | some magnitude => .decimal (toString magnitude)
  | none => s

/-- A pattern's source as a document's reader gives it: no spans, a constructor without its
leading dot or qualifiers (the instruction holds the resolved constructor), no parentheses. -/
private def spelling : MatchPatternSource → MatchPatternSource
  | .wildcard .. => .wildcard emptySpan emptySpan
  | .integerLiteral _ lit => .integerLiteral emptySpan ⟨emptySpan, publicLiteral lit.value⟩
  | .binder _ name => .binder emptySpan name
  | .constructor _ _ _ name arity => .constructor emptySpan none [] name arity
  | .group _ inner => spelling inner
  | .tuple _ arity => .tuple emptySpan arity

private def literal (r : BodyRenaming) (v : IntegerLiteralResolution) : IntegerLiteralResolution :=
  { v with requirement := r.req v.requirement }

private def instruction (r : BodyRenaming) : MatchPatternInstruction → MatchPatternInstruction
  | .binder b => .binder (r.binder b)
  | .integerLiteral src v => .integerLiteral (publicLiteral src) (r.literal v)
  | i => i

private def pattern (r : BodyRenaming) (p : TypedMatchPattern) : TypedMatchPattern :=
  { p with source := spelling p.source, requirements := p.requirements.map r.req
           resolution := match p.resolution with
           | .integerLiteral s v => .integerLiteral (publicLiteral s) (r.literal v)
           | .binder b => .binder (r.binder b)
           | .constructor c args => .constructor c (args.map r.instruction)
           | .tuple args => .tuple (args.map r.instruction)
           | .uint256Word args => .uint256Word (args.map r.instruction)
           | .boolLiteral b => .boolLiteral b
           | .integerLiteralVia s v args =>
               .integerLiteralVia (publicLiteral s) (r.literal v) (args.map r.instruction)
           | .wildcard => .wildcard }

private def coercion (r : BodyRenaming) (c : CoercionStep) : CoercionStep :=
  { c with requirement := r.req c.requirement, methodRequirements := c.methodRequirements.map r.req }

private def call (r : BodyRenaming) : CallResolution → CallResolution
  | .indirect m => .indirect { m with argumentCoercions := m.argumentCoercions.map r.coercion }
  | .declaration f => .declaration (r.instantiation f)
  | c => c

private def exprForm (r : BodyRenaming) : ExpressionForm → ExpressionForm
  | .integerLiteral s v => .integerLiteral (publicLiteral s) (r.literal v)
  | .fromIntegerLiteral s v => .fromIntegerLiteral (publicLiteral s) (r.literal v)
  | .fromInteger e t => .fromInteger (r.expr e) t
  | .reference name (.local id) => .reference name (.local (r.localId id))
  | .reference name (.declaration f) =>
    .reference ((r.functionName f.declaration).getD name) (.declaration (r.instantiation f))
  | .literal v => .literal (publicLiteral v)
  | .reference name ref => .reference name ref
  | .group e => .group (r.expr e)
  | .tuple es => .tuple (es.map r.expr)
  | .unary op e => .unary op (r.expr e)
  | .binary l op e => .binary (r.expr l) op (r.expr e)
  | .conditional c t e => .conditional (r.expr c) (r.expr t) (r.expr e)
  | .lambda bs t body => .lambda (bs.map r.binder) t (body.map r.stmt)
  | .call f args c => .call (r.expr f) (args.map r.expr) (r.call c)
  | .constructor c args => .constructor c (args.map r.expr)
  | .member e n i => .member (r.expr e) n i
  | .proxy t => .proxy t
  | .index e i => .index (r.expr e) (r.expr i)
  | .newArray t e => .newArray t (r.expr e)
  | .arrayLength e => .arrayLength (r.expr e)
  | .arrayIndex e i => .arrayIndex (r.expr e) (r.expr i)
  | .arrayLiteral t es => .arrayLiteral t (es.map r.expr)
  | .arraySlice e start stop => .arraySlice (r.expr e) (start.map r.expr) (stop.map r.expr)
  | .toArray t e => .toArray t (r.expr e)
  | .elementRef e i => .elementRef (r.expr e) (r.expr i)
  | .memrefLoad e => .memrefLoad (r.expr e)
  | .memrefStore e v => .memrefStore (r.expr e) (r.expr v)
  | .methodCall t n ts args => .methodCall t n ts (args.map r.expr)
  | .stringPrim op es => .stringPrim op (es.map r.expr)

private def assignment (r : BodyRenaming) (a : AssignmentResolution) : AssignmentResolution :=
  { requirements := a.requirements.map r.req
    target := { a.target with root := r.localId a.target.root, projections := a.target.projections.map fun
      | .index e => .index (r.expr e)
      | .element e => .element (r.expr e)
      | .member n i => .member n i } }

private def item (r : BodyRenaming) : ForItemForm → ForItemForm
  | .letDecl b e => .letDecl (r.binder b) (e.map r.expr)
  | .expression e => .expression (r.expr e)
  | .assignValue a op e => .assignValue (r.assignment a) op (r.expr e)
  | .assignBitNot a => .assignBitNot (r.assignment a)

private def stmtForm (r : BodyRenaming) : StatementForm → StatementForm
  | .letDecl b e => .letDecl (r.binder b) (e.map r.expr)
  | .returnStmt e => .returnStmt (e.map r.expr)
  | .expression e semi => .expression (r.expr e) semi
  | .assignValue a op e => .assignValue (r.assignment a) op (r.expr e)
  | .assignBitNot a => .assignBitNot (r.assignment a)
  | .ifThen c t e => .ifThen (r.expr c) (t.map r.stmt) (e.map (·.map r.stmt))
  | .block ss => .block (ss.map r.stmt)
  | .matchWith m => .matchWith {
      scrutinee := r.expr m.scrutinee, hiddenScrutinee := r.localId m.hiddenScrutinee
      cases := m.cases.map fun c => ⟨emptySpan, r.pattern c.pattern, c.body.map r.stmt⟩
      defaultBody := m.defaultBody.map (·.map r.stmt), requirements := m.requirements.map r.req
      parts := m.parts.map r.expr }
  | .forLoop init c post body => .forLoop (init.map r.item) (r.expr c) (post.map r.item) (body.map r.stmt)
  | .whileLoop c body => .whileLoop (r.expr c) (body.map r.stmt)
  | .breakStmt => .breakStmt
  | .continueStmt => .continueStmt
  | .assembly locals block => .assembly (locals.map r.localId) block

def node (r : BodyRenaming) : Node → Node
  | .expression n =>
    let start := match n.form with
      | .reference _ (.local b) => if b ∈ r.monoLocals then none else n.localSchemeInstantiationStart
      | _ => n.localSchemeInstantiationStart
    .expression { n with id := r.expr n.id, span := emptySpan, form := r.exprForm n.form
                         requirements := n.requirements.map r.req, coercions := n.coercions.map r.coercion
                         localSchemeInstantiationStart := start }
  | .statement n => .statement { n with id := r.stmt n.id, span := emptySpan, form := r.stmtForm n.form }

def row (r : BodyRenaming) (q : SolvedRequirement) : SolvedRequirement := { q with id := r.req q.id }

/-- The observable table operations under a change of coordinates, including the primary
owners of requirement rows. The executable check also compares the entire renamed node. -/
structure Preserves (r : BodyRenaming) (before after : BodyDefinition) : Prop where
  roots : after.source.roots = before.source.roots.map r.nodeId
  lookup : ∀ n ∈ before.source.nodes, after.source.lookupNodeId? (r.nodeId n.id) = some (r.node n)
  children : ∀ n ∈ before.source.nodes, (r.node n).references = n.references.map r.nodeId
  owners : ∀ n ∈ before.source.nodes, (r.node n).primaryRequirementIds = n.primaryRequirementIds.map r.req
  ledger : ∀ q ∈ before.solvedRequirements,
    after.solvedRequirements.find? (fun m => decide (m.id = r.req q.id)) = some (r.row q)

private instance : DecidableEq TypedTraitResolution.Evidence := by
  letI : BEq ProgramTraitId := instBEqOfDecidableEq
  letI : BEq ProgramImplId := instBEqOfDecidableEq
  exact instDecidableEqOfLawfulBEq

deriving instance DecidableEq for PredicateEvidence
deriving instance DecidableEq for SolvedRequirement

instance (r : BodyRenaming) (b a : BodyDefinition) : Decidable (r.Preserves b a) :=
  decidable_of_iff (a.source.roots = b.source.roots.map r.nodeId ∧
    (∀ n ∈ b.source.nodes, a.source.lookupNodeId? (r.nodeId n.id) = some (r.node n)) ∧
    (∀ n ∈ b.source.nodes, (r.node n).references = n.references.map r.nodeId) ∧
    (∀ n ∈ b.source.nodes, (r.node n).primaryRequirementIds = n.primaryRequirementIds.map r.req) ∧
    (∀ q ∈ b.solvedRequirements, a.solvedRequirements.find? (fun m => decide (m.id = r.req q.id)) =
      some (r.row q))) ⟨fun ⟨roots, lookup, children, owners, ledger⟩ =>
    ⟨roots, lookup, children, owners, ledger⟩, fun h =>
    ⟨h.roots, h.lookup, h.children, h.owners, h.ledger⟩⟩

end BodyRenaming

structure CanonicalBody (original : BodyDefinition) where
  body : BodyDefinition
  positions : BodyPositions
  coordinates : BodyRenaming
  preserves : coordinates.Preserves original body

private inductive Visit where
  | node (id : NodeId)
  | requirement (id : RequirementId)

/-- A pattern owns its rows at the match node, but the reader encounters them after
the scrutinee and immediately before the body of that arm. A loop similarly reads
each header item in place. All occurrence edges retain their source order. -/
private def visits (n : Node) : List Visit :=
  match n with
  | .statement {form := .matchWith m, ..} =>
    let arms := m.cases.flatMap fun c =>
      c.pattern.requirements.map Visit.requirement ++ c.references.map Visit.node
    .node (.expression m.scrutinee) :: arms ++
      (m.defaultBody.getD []).map (fun s => .node (.statement s))
  | .statement {form := .forLoop init cond post body, ..} =>
    let item := fun (i : ForItemForm) =>
      i.primaryRequirementIds.map Visit.requirement ++ i.references.map Visit.node
    init.flatMap item ++ [.node (.expression cond)] ++ post.flatMap item ++
      body.map (fun s => .node (.statement s))
  | _ => n.primaryRequirementIds.map Visit.requirement ++ n.references.map Visit.node

/-- A body's nodes and requirement rows in the order a reader meets them. -/
def preorder (b : BodyDefinition) : Except String (Array Node × Array RequirementId) := do
  let mut todo := b.source.roots.map Visit.node
  let mut ordered := #[]
  let mut rows := #[]
  let mut seen : Std.HashSet Nat := {}
  for _ in [:b.source.nodes.length + b.solvedRequirements.length] do
    let head :: rest := todo | throw "unreachable occurrence or requirement in source table"
    match head with
    | .requirement id =>
      rows := rows.push id
      todo := rest
    | .node id =>
      let some n := b.source.lookupNodeId? id | throw s!"missing occurrence {id.occurrenceId.index}"
      if seen.contains n.occurrenceId.index then throw s!"repeated occurrence {n.occurrenceId.index}"
      seen := seen.insert n.occurrenceId.index
      ordered := ordered.push n
      todo := visits n ++ rest
  unless todo.isEmpty do throw "source edges exceed the node and requirement tables"
  return (ordered, rows)

private def positions (keys : List Nat) : Std.HashMap Nat Nat :=
  keys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}

private def nodeBinders (n : Node) : List TypedBinder := Id.run do
  match n with
  | .expression { form := .lambda bs .., .. } => return bs
  | .statement { form := .letDecl b _, .. } => return [b]
  | .statement { form := .forLoop init _ post _, .. } =>
    return (init ++ post).filterMap fun | .letDecl b _ => some b | _ => none
  | .statement { form := .matchWith m, .. } =>
    return m.cases.flatMap fun c =>
      c.pattern.coverageRow.filterMap fun | .binder b => some b | _ => none
  | _ => return []

/-- Prepare a checked body for publication. The original lookups, ordered edges, row owners
and evidence must survive renumbering. Spans are kept in a separate diagnostic table. Given each
function's type parameters, an instantiation's substitution is listed in their order. -/
def canonicalBody (functionName : Resolved.DeclarationId → Option String) (b : BodyDefinition)
    (parameters : Resolved.DeclarationId → Option (List TypeSystem.TypeParameterId) := fun _ => none) :
    Except String (CanonicalBody b) := do
  validateBody b
  let (ordered, requirementIds) ← preorder b
  let nodes := ordered.toList
  let binders := b.source.inputs ++ (nodes.flatMap nodeBinders).mergeSort
    (fun x y => x.id.binderIndex ≤ y.id.binderIndex)
  let hidden := nodes.filterMap fun
    | .statement {form := .matchWith m, ..} => some m.hiddenScrutinee.binderIndex
    | _ => none
  let ids := requirementIds.toList
  let r : BodyRenaming := {
    occurrences := positions (nodes.map (·.occurrenceId.index)), requirements := positions (ids.map (·.index))
    locals := positions (binders.map (·.id.binderIndex) ++ hidden)
    monoLocals := (binders.filter (·.scheme.quantified.isEmpty)).map (·.id), functionName, parameters }
  let rows ← ids.mapM fun id => do
    let some row := b.solvedRequirements.find? (·.id == id) | throw s!"missing requirement {id.index}"
    return r.row row
  let after := { b with solvedRequirements := rows
                        source := { b.source with inputs := b.source.inputs.map r.binder
                                                  roots := b.source.roots.map r.nodeId, nodes := nodes.map r.node } }
  validateBody after
  if h : r.Preserves b after then
    return ⟨after, ⟨b.source.inputs, ordered, requirementIds⟩, r, h⟩
  else
    throw "canonical body does not preserve lookups, ordered children or requirement ownership"

end Solcore.Prove.Load
