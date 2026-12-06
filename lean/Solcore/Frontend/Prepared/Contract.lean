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
  deriving Repr

structure Surface where
  environment : ProgramEnvironment
  members : List Member
  deriving Repr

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
    return ⟨body, [], uses, lets⟩
  | .fieldRef place => return ⟨fieldRefBody place, [], [], []⟩
  | .initializer plan =>
    let mut stores := #[]
    let mut origins := #[]
    let mut sites := #[]
    for a in plan.assignments do
      let some f := fields.members.find? (·.declaration.value.name == a.name)
        | throw (.missingHead a.target)
      let generated ← (a.assignment f.type fields.mappingId).mapError Error.preparation
      let (stmt, uses) ← lower [] ⟨generated.statement.span, [generated.statement]⟩
      stores := stores ++ stmt.value.toArray
      sites := sites ++ uses.toArray
      origins := origins.push ⟨generated, f.declaration.value.type⟩
    let tail := (plan.constructor.map (·.value.body)).getD ⟨s, [ret (unit s)]⟩
    let (body, uses) ← lower params tail
    return ⟨{body with value := stores.toList ++ body.value}, origins.toList, sites.toList ++ uses, []⟩
  | .copyArguments ctor =>
    let arity := (ctor.map (·.value.parameters.elements.length)).getD 0
    return ⟨copyArgumentsBody s contract (← argType sig) arity, [], [], []⟩
  | .deployment init copier payable =>
    let is ← signatureOf m init
    let cs ← signatureOf m copier
    return ⟨deploymentBody s contract is.name.value cs.name.value (← argType cs)
      is.parameters.elements.length payable, [], [], []⟩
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
  let env := {env with declarations := env.declarations.filter (fun f =>
    !dataIds.contains f.id && (f.id.moduleId != m.written.id || f.kind != .function ||
      writtenIds.contains f.id)) ++ data}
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
    members := members.push ⟨f.origin.key, f.path, fid, lowered.assignments, lowered.uses⟩
    heads := heads.push head
  return ⟨{env with declarations := env.declarations ++ heads.toList}, members.toList⟩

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
private def orderCallParameters (n : Node) : Node := Id.run do
  let .expression e := n | return n
  let order := fun (i : DeclarationInstantiation) => {i with
    parameterSubstitution := i.parameterSubstitution.mergeSort fun a b => a.1.index ≤ b.1.index}
  match e.form with
  | .reference name (.declaration i) => return .expression {e with form := .reference name (.declaration (order i))}
  | .call head args (.declaration i) => return .expression {e with form := .call head args (.declaration (order i))}
  | _ => return n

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

/-- A still-unconstrained integer literal on a direct field write can be
resolved at the field's value type. Read that type from the checked reference
in this instantiation. An ordinary successful Assign selection takes precedence. -/
private def constrainFieldLiterals (c : Surface) (ctx : Context) (state : State) :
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
  let ctx : Context := {
    environment := env
    signatures := sigs
    scope := .ofDeclaration d sig.typeParameterNames
    typeParameters := sig.scheme.parameters
    assumptions := sig.scheme.predicates
  }
  let locals := (sig.parameterNames.zip sig.parameterTypes).map fun (n,t) => (n, Scheme.mono t)
  let initial := State.initial sig.id locals sig.parameterComptime sig.source.value.comptimeLets
  let ss := sig.source.value.body.value
  if let some span := nonFinalReturnInStatements fuel ss then throw (.nonFinalReturn span)
  let mut state := initial.restoreLexicalScope ⟨[], []⟩
  let mut stores := #[]
  for s in ss, a in assignments do
    let (stmt, next) ← inferInitialStore ctx sig fuel s a state
    stores := stores.push stmt
    state := next
  let expected := Ty.productMany sig.returnTypes
  let body ← @Detail.inferStatementsFuel ⟨true⟩ fuel ctx (ss.drop assignments.length) expected
    (state.restoreLexicalScope initial.lexicalScope)
  let checkedState ← Detail.unify body.state body.type expected
  let checkedState ← if guideLiterals then constrainFieldLiterals c ctx checkedState else pure checkedState
  let result ← Detail.finalize ctx expected checkedState ((stores.toList ++ body.statements).map NodeId.statement)
  let after ← Detail.completeLocals ctx {checkedState with nodes := result.typedSource.nodes, inputs := result.typedSource.inputs}
  let source := {result.typedSource with nodes := after.nodes}
  Detail.validateSourceGraph source
  Detail.validateSourceExpressionTypeFormation ctx source
  return {
    declaration := sig.id
    type := sig.scheme.body
    inferredBodyType := result.type
    returnComptime := sig.returnComptime
    substitution := result.substitution
    solvedRequirements := result.solvedRequirements
    typedBody := source
  }

/-- Use the scope's complete signatures, including the imported checked prefix. -/
def Surface.checkMember (c : Surface) (sigs : ProgramSignatures) (m : Member)
    (fuel : Nat := 1024) : Except Error CheckedMember := do
  let some sig := sigs.functions.find? (·.id == m.id) | throw (.missingHead m.key)
  let first := if m.assignments.isEmpty then checkFullSourceFunctionBody c.environment sigs sig fuel
    else checkMemberBody c sigs sig m.assignments fuel false
  let infer := match first with
    | .error (.noTraitImplementation _) => checkMemberBody c sigs sig m.assignments fuel true
    | other => other
  let checked ← infer.mapError fun e =>
      let name := match e with
        | .noMatchingOverload n _ | .unknownVariable n => some n
        | _ => none
      let atSite := name.bind fun n => (m.uses.find? (·.value == n)).map (·.span)
      .inference (atSite.getD sig.source.span) e
  let checked := {checked with typedBody := {checked.typedBody with nodes := checked.typedBody.nodes.map orderCallParameters}}
  return ⟨m, checked, checked.typedBody.roots.zip (m.assignments.map (·.source))⟩

def Surface.checkMembers (c : Surface) (sigs : ProgramSignatures) : Except Error (List CheckedMember) :=
  c.members.mapM (c.checkMember sigs ·)

/-- Standalone strict entry. The join can form the same heads with cached std
signatures and call `Surface.checkMembers` directly. -/
def check (m : Prepared.Module) (env : ProgramEnvironment) (contract : Key) :
    Except Error (List CheckedMember) := do
  let c ← surface m env contract
  c.checkMembers (← (buildProgramSignatures c.environment).mapError Error.headers)

end Solcore.Frontend.Prepared.Contract
