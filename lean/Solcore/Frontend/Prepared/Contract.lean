import Solcore.Frontend.Prepared.Contract.FieldType
import Solcore.Frontend.Prepared.Contract.Fields
import Solcore.Frontend.Prepared.Contract.Constructor
import Solcore.Frontend.SourceInference.Program
import Solcore.Frontend.StandardReach

/-! Executable contract members in the full-source profile. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open Syntax TypeSystem SourceInference

inductive Error where
  | profile
  | missingHead (key : Key)
  | malformed (span : SourceSpan)
  | preparation (error : Prepared.Error)
  | type (span : SourceSpan) (error : ProgramTypeResolutionError)
  | field (error : FieldError)
  | headers (errors : List ProgramSignatureError)
  | inference (span : SourceSpan) (error : SourceInference.Error)
  /-- What `SourceChecks.afterInference` reports for a member whose inference refused a write. -/
  | afterInference (diagnostics : List SourceChecks.Diagnostic)
  deriving Repr

structure InitialStore where
  source : GeneratedAssignment
  fieldType : TypeExpr
  deriving Repr

structure Member where
  key : Key
  path : List String
  id : Resolved.DeclarationId
  /-- Site and provenance of each leading field assignment, in execution order. -/
  assignments : List InitialStore
  uses : List Identifier
  /-- The enclosing contract's declaration. -/
  contract : Resolved.DeclarationId
  /-- The member as written, for the checks that read written syntax: a method's or the
  fallback's declaration, or for the constructor's initializer the field initializers as
  written assignments followed by the constructor's body. `none` for a generated recipe.
  The head's body is the lowered one; its spans are the written ones. -/
  written : Option FunctionDecl
  deriving Repr

/-- A contract's scope is the program's environment with `hidden` removed (module functions
that a member overload set shadows) and `added` appended (prepared name types, the contract's
local types, then its member heads). `environment` is that result. -/
structure Surface where
  environment : ProgramEnvironment
  members : List Member
  hidden : List Resolved.DeclarationId
  added : List ProgramDeclaration
  fields : Fields
  deriving Repr

/-- The contract's scope over `program`, which need not be the environment `surface` read. -/
def Surface.over (c : Surface) (program : ProgramEnvironment) : ProgramEnvironment :=
  {program with declarations := program.declarations.filter (!c.hidden.contains ·.id) ++ c.added}

/-- Each field's name and resolved type, as the written-source checks take a contract's roots. -/
def Surface.fieldRoots (c : Surface) : List (String × Ty) :=
  c.fields.members.map fun f => (f.declaration.value.name.value, f.type)

private def signatureOf (m : Prepared.Module) (key : Key) : Except Error FunctionSignature := do
  let some d := m.find? key | throw (.missingHead key)
  let .function sig _ := d.head | throw (.missingHead key)
  return sig

private def argType (sig : FunctionSignature) : Except Error TypeExpr := do
  let some [ty] := sig.returnsClause.map (·.types.elements) | throw (.malformed sig.span)
  return ty

private def fieldError (e : ProgramTypeResolutionError) (t : TypeExpr) := Error.type t.span e

private def formFields (m : Prepared.Module) (env : ProgramEnvironment) (contract : Key)
    (scope : ProgramTypeScope) : Except Error Fields := do
  let mapping := (SourceTypeItem.mapping.declaration? env).map (·.id)
  let array := (SourceTypeItem.array.declaration? env).map (·.id)
  let imports ← (buildProgramImports env scope.currentModule).mapError fun e =>
    Error.type ⟨m.written.source.source, 0, 0⟩ (.importVisibility e)
  let mut fs := #[]
  for d in m.declarations do
    if d.origin.key.anchor.item != contract.anchor.item then continue
    let .function _ (.fieldRef place) := d.head | continue
    let t := place.field.value.type
    let resolve := fun (t : TypeExpr) => (resolveProgramTypeExpr env scope t).mapError (fieldError · t)
    let ty ← resolve t
    fs := fs.push ⟨place.field, ty, referenceAnnotations env scope imports mapping array ty t⟩
  return ⟨fs.toList, mapping, array⟩

private structure Lowered where
  block : Block
  assignments : List InitialStore := []
  uses : List Identifier := []
  comptimeLets : List SourceSpan := []
  written : Option Block := none

private def lowerBody (m : Prepared.Module) (fields : Fields) (d : Declaration)
    (sig : FunctionSignature) (recipe : Body) (fuel : Nat) : Except Error Lowered := do
  let s := d.origin.span
  let some contract := d.path.head? | throw (.malformed s)
  let params := sig.parameters.elements.filterMap fun p => match p.value with
    | .typed _ n _ => some n.value | _ => none
  let lower := fun names b => (fields.lower names b fuel).mapError Error.field
  match recipe with
  | .written b lets =>
    let (body, uses) ← lower params b
    return ⟨body, [], uses, lets, some b⟩
  | .fieldRef place => return ⟨fieldRefBody place, [], [], [], none⟩
  | .initializer plan =>
    let mut stores := #[]
    let mut origins := #[]
    let mut sites := #[]
    let mut written := #[]
    for a in plan.assignments do
      let some f := fields.members.find? (·.declaration.value.name == a.name)
        | throw (.missingHead a.target)
      let generated ← (a.assignment f.type fields.mappingId).mapError Error.preparation
      let (stmt, uses) ← lower [] ⟨generated.statement.span, [generated.statement]⟩
      stores := stores ++ stmt.value.toArray
      written := written.push generated.statement
      sites := sites ++ uses.toArray
      origins := origins.push ⟨generated, f.declaration.value.type⟩
    let tail := (plan.constructor.map (·.value.body)).getD ⟨s, [ret (unit s)]⟩
    let (body, uses) ← lower params tail
    return ⟨{body with value := stores.toList ++ body.value}, origins.toList, sites.toList ++ uses, [],
      some {tail with value := written.toList ++ tail.value}⟩
  | .copyArguments ctor =>
    let arity := (ctor.map (·.value.parameters.elements.length)).getD 0
    return ⟨copyArgumentsBody s contract (← argType sig) arity, [], [], [], none⟩
  | .deployment init copier payable =>
    let is ← signatureOf m init
    let cs ← signatureOf m copier
    return ⟨deploymentBody s contract is.name.value cs.name.value (← argType cs)
      is.parameters.elements.length payable, [], [], [], none⟩
  | _ => throw (.missingHead d.origin.key)

/-- Build the contract-local overlay before resolving any call. Written functions
of the enclosing module remain visible unless shadowed by a member overload set. -/
def surface (m : Prepared.Module) (env : ProgramEnvironment) (contract : Key) : Except Error Surface := do
  unless env.profile == .fullSource do throw .profile
  let some d := m.find? contract | throw (.missingHead contract)
  let .contract _ _ := d.head | throw (.missingHead contract)
  let some id := m.declarationId? contract | throw (.missingHead contract)
  let some owner := env.declaration? id | throw (.missingHead contract)
  let fuel := StandardReach.itemFuel owner.source
  let data := m.declarations.filterMap (m.additionalType? contract)
  let dataIds := data.map (·.id)
  let visible := (m.functionsInScope contract).filter (·.origin.key.anchor.member.isNone)
  let writtenIds := visible.filterMap fun f => m.declarationId? f.origin.key
  let hidden := (env.declarations.filter fun f => dataIds.contains f.id ||
    (f.id.moduleId == m.written.id && f.kind == .function && !writtenIds.contains f.id)).map (·.id)
  let program := env
  let env := {env with declarations := env.declarations.filter (!hidden.contains ·.id) ++ data}
  let fields ← formFields m env contract (.ofDeclaration owner)
  let mut members := #[]
  let mut heads := #[]
  for f in m.declarations do
    if f.origin.key.anchor.item != contract.anchor.item then continue
    let .function sig body := f.head | continue
    if let .runtime _ := body then continue
    if let .sigString _ := body then continue
    let some fid := m.declarationId? f.origin.key | throw (.missingHead f.origin.key)
    let lowered ← lowerBody m fields f sig body fuel
    let sig := match body with
      | .fieldRef p => {sig with name := ⟨sig.name.span, fieldName p.field.value.name⟩}
      | _ => sig
    let head := m.functionDecl f sig lowered.block lowered.comptimeLets fid
    let written := lowered.written.map fun b => ⟨f.origin.span, ⟨sig, b, lowered.comptimeLets⟩⟩
    members := members.push ⟨f.origin.key, f.path, fid, lowered.assignments, lowered.uses, id, written⟩
    heads := heads.push head
  let c : Surface := ⟨program, members.toList, hidden, data ++ heads.toList, fields⟩
  return {c with environment := c.over program}

/-- The checker uses contract-local overload names. Published function signatures
use the qualified contract paths that the common publisher puts on references. -/
def Surface.publicSignatures (c : Surface) (sigs : ProgramSignatures) : ProgramSignatures :=
  {sigs with functions := sigs.functions.map fun f =>
    match c.members.find? (·.id == f.id) with
    | some m => {f with name := String.intercalate "." m.path}
    | none => f}

structure CheckedMember where
  member : Member
  checked : CheckedFunction
  /-- Original generated statements keyed by their final typed root. -/
  origins : List (NodeId × GeneratedAssignment)
  deriving Repr

/-- Native instantiation accumulates bindings in solver order. Publish direct
call operands in the callee's declaration order, including its reference node. -/
def orderCallParameters (n : Node) : Node := Id.run do
  let .expression e := n | return n
  let order := fun (i : DeclarationInstantiation) => {i with
    parameterSubstitution := i.parameterSubstitution.mergeSort fun a b => a.1.index ≤ b.1.index}
  match e.form with
  | .reference name (.declaration i) => return .expression {e with form := .reference name (.declaration (order i))}
  | .call head args (.declaration i) => return .expression {e with form := .call head args (.declaration (order i))}
  | _ => return n

/-- `orderCallParameters` on every node of a typed body. -/
def orderedCalls (typed : TypedSource) : TypedSource :=
  {typed with nodes := typed.nodes.map orderCallParameters}

/-- The initializer itself is checked at the field's declared type. Its store
uses the ordinary method resolver, including the ordered Assign evidence. -/
private def inferInitialStore (ctx : Context) (sig : ProgramFunctionSignature) (fuel : Nat)
    (s : Statement) (a : InitialStore) (state : State) :
    Except SourceInference.Error (StatementId × State) := do
  let .expression e true := s.value | throw (.malformedFunctionType sig.id)
  let .call callee ⟨_, [ref, value]⟩ := e.value | throw (.malformedFunctionType sig.id)
  let some (path, name) := Detail.calleeQualifiedIdentifier? callee | throw (.malformedFunctionType sig.id)
  let some (trait, method) := Detail.qualifiedTraitMethod? ctx path name
    | throw (.noMatchingOverload (String.intercalate "." (path ++ [name])) [])
  let t ← Detail.resolveSourceType ctx a.fieldType
  let (stmt, state) := state.allocateStatementId
  let (callId, state) := state.allocateExpressionId
  let (ref, state) ← @Detail.inferExprFuel ⟨true⟩ fuel ctx ref none state
  let (value, state) ← @Detail.inferExprFuel ⟨true⟩ fuel ctx value (some t) state
  let (app, state) ← Detail.recordTraitMethodCall ctx e callId trait method [ref, value] (some .unit) state
  return (stmt, state.recordNode (.statement ⟨stmt, s.span, .unit, .expression app.id true⟩))

/-- The initial stores, run before the body's statements in an empty lexical scope; the
caller restores the parameters' scope after them. Each store is checked at its field's
declared type. Returns the stores' statements in order. -/
def storePrefix (sig : ProgramFunctionSignature) (stores : List Statement)
    (assignments : List InitialStore) (fuel : Nat := 1024) (ctx : Context) (state : State) :
    Except SourceInference.Error (List StatementId × State) := do
  let mut state := state.restoreLexicalScope ⟨[], []⟩
  let mut ids := #[]
  for s in stores, a in assignments do
    let (stmt, next) ← inferInitialStore ctx sig fuel s a state
    ids := ids.push stmt
    state := next
  return (ids.toList, state)

/-- A still-unconstrained integer literal on a direct field write can be
resolved at the field's value type. Read that type from the checked reference
in this instantiation. An ordinary successful Assign selection takes precedence.
Run on the retry only, after the body's type is unified and before finishing. -/
def constrainFieldLiterals (c : Surface) (ctx : Context) (state : State) :
    Except SourceInference.Error State := do
  let some (assign, _) := Detail.qualifiedTraitMethod? ctx ["Assign"] "assign" | return state
  let source : TypedSource := ⟨state.owner, state.inputs, [], state.nodes⟩
  let mut result := state
  for n in source.nodes do
    let .expression {form := .methodCall trait "assign" _ [ref, rhs], ..} := n | continue
    unless trait == assign.id do continue
    let some r := source.lookupExpression? ref | continue
    let .call _ [] (.declaration i) := r.form | continue
    unless c.members.any (fun m => m.id == i.declaration && m.key.generated == some .fieldRef) do continue
    let some v := source.lookupExpression? rhs | continue
    let .integerLiteral .. := v.form | continue
    let .variable _ := result.resolve v.type | continue
    let .application _ target := result.resolve r.type | continue
    result ← Detail.unify result v.type target
  return result

/-- The prefix and written statements share a solver, occurrence inventory and
ledger. Only lexical bindings change at the constructor boundary. -/
private def checkMemberBody (c : Surface) (sigs : ProgramSignatures)
    (sig : ProgramFunctionSignature) (assignments : List InitialStore) (fuel : Nat)
    (guideLiterals : Bool) : Except SourceInference.Error CheckedFunction := do
  let env := c.environment
  let some d := env.declaration? sig.id | throw (.malformedFunctionType sig.id)
  let ctx := SourceInference.withoutWholeMappingWriters {
    environment := env
    signatures := sigs
    scope := .ofDeclaration d sig.typeParameterNames
    typeParameters := sig.scheme.parameters
    assumptions := sig.scheme.predicates
  }
  let locals := (sig.parameterNames.zip sig.parameterTypes).map fun (n,t) => (n, Scheme.mono t)
  let initial := State.initial sig.id locals sig.parameterComptime sig.source.value.comptimeLets
  let source ← if env.profile == .fullSource then SourceOperators.prepare fuel sig.source
    else pure sig.source
  let ss := source.value.body.value
  if let some span := nonFinalReturnInStatements fuel ss then throw (.nonFinalReturn span)
  let (stores, state) ← storePrefix sig (ss.take assignments.length) assignments fuel ctx initial
  let expected := Ty.productMany sig.returnTypes
  let body ← @Detail.inferStatementsFuel ⟨true⟩ fuel ctx (ss.drop assignments.length) expected
    (state.restoreLexicalScope initial.lexicalScope)
  let checkedState ← Detail.unify body.state body.type expected
  let checkedState ← if guideLiterals then constrainFieldLiterals c ctx checkedState else pure checkedState
  let result ← finalizeFullSource ctx expected checkedState ((stores ++ body.statements).map NodeId.statement)
  return {
    declaration := sig.id
    type := sig.scheme.body
    inferredBodyType := result.type
    returnComptime := sig.returnComptime
    substitution := result.substitution
    solvedRequirements := result.solvedRequirements
    typedBody := result.typedSource
  }

private def Surface.isMapping (c : Surface) : Option Ty → Bool
  | some (.mapping ..) => true
  | some (.application (.application (.constructor (.declaration id)) _) _) => c.fields.mappingId == some id
  | _ => false

/-- A field's mapping written as a whole lowers to a storage write whose writer std's `CanWrite`
does not give, so inference refuses the member by that missing predicate. The refusal is
placed as a local member's whole-mapping write is (`SourceChecks.WholeMapping.checkPlace`): at each
written place rooted at a field whose declared type is a mapping. A place rooted at a
parameter or local is left out, since its roots have the same type in both walks. -/
def Surface.wholeMappingWrites (c : Surface) (sigs : ProgramSignatures) (sig : ProgramFunctionSignature)
    (m : Member) : SourceInference.Error → List SourceChecks.Diagnostic
  | .noTraitImplementation p => Id.run do
    let some written := m.written | return []
    let some d := c.environment.declaration? sig.id | return []
    let ctx := SourceChecks.contextFor c.environment sigs sig d
    unless SourceChecks.WholeMapping.writesWholeMapping c.environment ctx.scope.currentModule p do
      return []
    let tree := SourceChecks.actions written
    let walk := fun (fields : List (String × Ty)) =>
      SourceChecks.WholeMapping.declaredWrites ctx tree (SourceChecks.WholeMapping.rootsFor ctx written fields)
    let typed := walk c.fieldRoots
    let untyped := walk (c.fieldRoots.map fun (n, _) => (n, .error))
    return (typed.zip untyped).filterMap fun ((span, t), (_, u)) =>
      if c.isMapping t && !c.isMapping u then
        some ⟨"SC0207", span, "a mapping cannot be assigned as a whole", none, []⟩
      else none
  | _ => []

/-- Use the scope's complete signatures, including the imported checked prefix. -/
def Surface.checkMember (c : Surface) (sigs : ProgramSignatures) (m : Member)
    (fuel : Nat := 1024) : Except Error CheckedMember := do
  let some sig := sigs.functions.find? (·.id == m.id) | throw (.missingHead m.key)
  let first := if m.assignments.isEmpty then checkFullSourceFunctionBody c.environment sigs sig fuel
    else checkMemberBody c sigs sig m.assignments fuel false
  let infer := match first with
    | .error (.noTraitImplementation _) => checkMemberBody c sigs sig m.assignments fuel true
    | other => other
  let checked ← match infer with
    | .ok checked => pure checked
    | .error e =>
      if let d :: ds := c.wholeMappingWrites sigs sig m e then throw (.afterInference (d :: ds))
      let name := match e with
        | .noMatchingOverload n _ | .unknownVariable n => some n
        | _ => none
      let atSite := name.bind fun n => (m.uses.find? (·.value == n)).map (·.span)
      throw (.inference (atSite.getD sig.source.span) e)
  let checked := {checked with typedBody := orderedCalls checked.typedBody}
  return ⟨m, checked, checked.typedBody.roots.zip (m.assignments.map (·.source))⟩

def Surface.checkMembers (c : Surface) (sigs : ProgramSignatures) : Except Error (List CheckedMember) :=
  c.members.mapM (c.checkMember sigs ·)

/-- Standalone strict entry. The join can form the same heads with cached std
signatures and call `Surface.checkMembers` directly. -/
def check (m : Prepared.Module) (env : ProgramEnvironment) (contract : Key) :
    Except Error (List CheckedMember) := do
  let c ← surface m env contract
  c.checkMembers (← (buildSourceProfileSignatures c.environment).mapError Error.headers)

end Solcore.Frontend.Prepared.Contract
