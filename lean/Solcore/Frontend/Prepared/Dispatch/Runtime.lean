import Solcore.Frontend.Prepared.Dispatch.Adapter
import Solcore.Frontend.ProgramChecking

/-! Typed method descriptors, their name dictionaries, and the generated call to std. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open Syntax TypeSystem SourceInference Prove.Load

private def need {α : Type} (o : Option α) (msg : String) : Except Error α :=
  match o with | some x => .ok x | none => .error (.unresolved msg)

/-- The runtime calls definitions from the defining std modules even when an
application declares a type or function with the same short name. -/
structure Standard where
  proxy : ProgramDataSignature
  method : ProgramDataSignature
  fallback : ProgramDataSignature
  contract : ProgramDataSignature
  tupleValue : ProgramDataSignature
  payable : Resolved.DeclarationId
  nonpayable : Resolved.DeclarationId
  defaultFallback : ProgramFunctionSignature
  sigString : ProgramTraitMethodSignature
  runContract : ProgramTraitMethodSignature

def Standard.resolve (s : ProgramSignatures)
    (spelling : Resolved.DeclarationId → String → String := fun id name => qualifiedName id.moduleId [name]) :
    Except Error Standard := do
  let data := fun n => need (s.dataTypes.find? (fun d => spelling d.id d.name == n)) n
  let method (n leaf : String) := do
    let t ← need (s.traits.find? (fun t => spelling t.id t.name == n)) n
    need (t.methods.find? (·.name == leaf)) (n ++ "." ++ leaf)
  let defaultName := "std:dispatch.fallback_default_implementation"
  return {
    proxy := ← data "std:std.Proxy", method := ← data "std:dispatch.Method"
    fallback := ← data "std:dispatch.Fallback", contract := ← data "std:dispatch.Contract"
    tupleValue := ← data "std:dispatch.TupleValue"
    payable := (← data "std:dispatch.Payable").id, nonpayable := (← data "std:dispatch.NonPayable").id
    defaultFallback := ← need (s.functions.find? (fun f => spelling f.id f.name == defaultName)) defaultName
    sigString := ← method "std:dispatch.SigString" "sigStr"
    runContract := ← method "std:dispatch.RunContract" "exec" }

structure Marker where
  dataType : ProgramDataSignature
  implementation : ProgramImplementationSignature
  body : CheckedFunction
  deriving Repr

def Marker.checkedMethod (m : Marker) (headerRules : List ProgramImplRule) : CheckedImplementationMethod :=
  ⟨⟨m.implementation.id, 0⟩, m.body, headerRules⟩

private def generatedSignature (d : Declaration) (id : Resolved.DeclarationId)
    (params : List ProgramFunctionParameter) (results : List Ty) : Except Error ProgramFunctionSignature := do
  let .function sig _ := d.head | throw (.unresolved "expected a function head")
  return { id, name := ".".intercalate d.path, parameters := params, returnTypes := results, returnComptime := false
           scheme := ⟨[], [], .function (.productMany (params.map (·.type))) (.productMany results)⟩
           source := ⟨d.origin.span, ⟨sig, ⟨d.origin.span, []⟩, []⟩⟩ }

/-- Reserve the typed runtime header with the other prepared heads, before selection. -/
def runtimeSignature (m : Module) (b : Bindings) (key : Key) : Except Error ProgramFunctionSignature := do
  let d ← need (m.find? key) "missing runtime"
  let .function _ (.runtime _) := d.head | throw (.unresolved "expected a generated runtime")
  generatedSignature d (← b.id key) [] []

private structure ExprRef where
  id : ExpressionId
  type : Ty

private abbrev Builder := StateT (Array Node) (Except Error)

private def expr (owner : Resolved.DeclarationId) (span : SourceSpan) (ty : Ty)
    (form : ExpressionForm) (requirements : List RequirementId := []) : Builder ExprRef := do
  let id : ExpressionId := ⟨⟨owner, (← get).size⟩⟩
  modify (·.push (.expression { id, span, type := ty, form, requirements }))
  return ⟨id, ty⟩

private def stmt (owner : Resolved.DeclarationId) (span : SourceSpan) (ty : Ty)
    (form : StatementForm) : Builder NodeId := do
  let id : StatementId := ⟨⟨owner, (← get).size⟩⟩
  modify (·.push (.statement ⟨id, span, ty, form⟩))
  return .statement id

private def finishBody (sig : ProgramFunctionSignature) (rows : List SolvedRequirement)
    (emit : Builder (List NodeId)) : Except Error CheckedFunction := do
  let (roots, nodes) ← emit.run #[]
  let inputs := sig.parameters.mapIdx fun i p =>
    { id := ⟨sig.id, i⟩, name := p.name, scheme := .mono p.type, comptime := p.comptime : TypedBinder }
  let typed : TypedSource := ⟨sig.id, inputs, roots, nodes.toList⟩
  let checked : CheckedFunction := {
    declaration := sig.id, type := sig.scheme.body, inferredBodyType := .productMany sig.returnTypes
    returnComptime := sig.returnComptime, substitution := [], solvedRequirements := rows, typedBody := typed }
  (validateBody (.ofChecked checked)).mapError Error.unresolved
  return checked

/-- Materialize one name marker, its instance head and its executable method.
Overloads use the first occurrence's marker key. Header rules are pinned after
all the instance heads have entered scope. -/
def marker (m : Module) (b : Bindings) (std : Standard) (k : Key) : Except Error Marker := do
  let d ← need (m.find? k) "missing marker"
  let .nameType := d.head | throw (.unresolved "expected a dispatch-name type")
  let head ← need (m.dataHead? d) "missing dispatch-name data head"
  let .enum e := head.source.value | throw (.unresolved "invalid dispatch-name data head")
  let id ← b.id k
  let implId ← b.id ⟨k.anchor, some .sigStringImpl⟩
  let method ← need (m.find? ⟨k.anchor, some .sigStringMethod⟩) "missing SigString method"
  let .function syn (.sigString text) := method.head | throw (.unresolved "missing SigString literal")
  let span := method.origin.span
  let ty := Ty.nominal id
  let params := [ProgramFunctionParameter.mk "p" (Ty.nominal std.proxy.id [ty]) false]
  let literal : Syntax.Expr := ⟨span, .literal ⟨span, .string ("\"" ++ text ++ "\"")⟩⟩
  let definition : FunctionDecl := ⟨span, ⟨syn, ⟨span, [⟨span, .returnStmt (some literal)⟩]⟩, []⟩⟩
  let methodId := ProgramImplMethodId.mk implId 0
  let sig : ProgramImplMethodSignature := {
    id := methodId, traitMethod := std.sigString.id, name := "sigStr", parameters := params
    returnTypes := [.string], returnComptime := false, wherePredicates := [], source := ⟨span, ⟨[], definition⟩⟩ }
  let typeExpr : TypeExpr := ⟨span, .named ⟨span, ⟨⟨e.value.name, []⟩⟩⟩ none⟩
  let impl : ProgramImplementationSignature := {
    id := implId, parameters := [], head := ⟨.declaration std.sigString.id.trait, ty, []⟩
    wherePredicates := [], methods := [sig]
    source := ⟨span, ⟨none, none, ⟨span, "SigString"⟩, ⟨span, ⟨typeExpr, []⟩⟩, none, span, [sig.source]⟩⟩ }
  let body ← finishBody (impl.functionSignatureOfMethod sig) [] do
    let value ← expr implId span .string (.stringPrim (.literal text.toUTF8.toList) [])
    return [← stmt implId span .string (.returnStmt (some value.id))]
  return ⟨⟨id, e.value.name.value, [], [], e⟩, impl, body⟩

/-- The selector receives actual callback heads, in descriptor order, including
the fallback. The heads retain arity even for two equal packed function types. -/
abbrev Select := List ProgramFunctionSignature → ProgramPredicate → Except Error PredicateEvidence

private def construct (owner : Resolved.DeclarationId) (span : SourceSpan)
    (data : ProgramDataSignature) (parameters : List Ty) (args : List ExprRef) : Builder ExprRef := do
  let ty := Ty.nominal data.id parameters
  let [ctor] := data.constructors | throw (.unresolved s!"{data.name}: expected a unique constructor")
  let (_, inst) ← liftM ((instantiateConstructor data ctor.id.constructorIndex ty).mapError
    fun why => Error.unresolved (reprStr why))
  unless inst.payloadTypes == args.map (·.type) do throw (.unresolved s!"{data.name}: descriptor payload mismatch")
  expr owner span ty (.constructor inst (args.map (·.id)))

private def descriptor (std : Standard) (owner : Resolved.DeclarationId) (span : SourceSpan)
    (data : ProgramDataSignature) (phantoms : List Ty) (callback : ProgramFunctionSignature)
    (args : List Ty) (result : Ty) : Builder ExprRef := do
  unless callback.parameterTypes == args && Ty.productMany callback.returnTypes == result do
    throw (.unresolved s!"{callback.name}: callback and ABI positions disagree")
  let ty := Ty.function (.productMany args) result
  let inst ← liftM ((instantiateFunction callback ty none).mapError fun why => Error.unresolved (reprStr why))
  unless inst.predicates.isEmpty do throw (.unresolved s!"{callback.name}: unresolved callback predicates")
  let proxies ← phantoms.mapM fun t => construct owner span std.proxy [t] []
  let fn ← expr owner span ty (.reference callback.name (.declaration inst))
  construct owner span data (phantoms ++ [ty]) (proxies ++ [fn])

private def pack (owner : Resolved.DeclarationId) (span : SourceSpan) : List ExprRef → Builder ExprRef
  | [] => expr owner span .unit (.tuple [])
  | [x] => pure x
  | x :: y :: xs => do
    let tail ← pack owner span (y :: xs)
    expr owner span (.product x.type tail.type) (.tuple [x.id, tail.id])

/-- Generate the call and its one designated dictionary. Call-value, short-calldata
and selector branches are the chosen std definitions' executable bodies. -/
def runtimeBody (std : Standard) (s : Surface) (sig : ProgramFunctionSignature)
    (function : Resolved.DeclarationId → Option ProgramFunctionSignature) (select : Select) :
    Except Error CheckedFunction := do
  unless s.info.runtime == some sig.id && sig.parameterTypes.isEmpty && Ty.productMany sig.returnTypes == Ty.unit do
    throw (.unresolved "expected the generated runtime signature")
  let span := sig.source.span
  let callbacks ← s.methods.mapM fun m =>
    need (function (m.adapter.getD m.row.function)) ("missing callback " ++ m.row.name)
  let tupleValue := fun (w : Bool) (t : Ty) => if w then Ty.nominal std.tupleValue.id [t] else t
  let fb ← match s.info.fallback with
    | none => pure std.defaultFallback
    | some f => need (function f.function) "missing declared fallback"
  let guardType := fun p => Ty.nominal (if p then std.payable else std.nonpayable)
  let ((contract, call), nodes) ← (do
    let mut descriptors := #[]
    for m in s.methods, f in callbacks do
      -- An adapter's positions are the method's with each tuple or `()` as `TupleValue<t>`.
      let adapted := m.adapter.isSome
      let args := m.inputs.map fun v => tupleValue (adapted && wrapsArgument v.type) v.type
      let results := m.outputs.map (·.type)
      let ret := Ty.productMany (results.map fun t => tupleValue (adapted && wrapsResult results.length t) t)
      let ps := [Ty.nominal m.nameType, guardType m.row.payable, Ty.productMany args, ret]
      descriptors := descriptors.push (← descriptor std sig.id span std.method ps f args ret)
    let methods ← pack sig.id span descriptors.toList
    let payable := s.info.fallback.any (·.payable)
    let fallback ← descriptor std sig.id span std.fallback [guardType payable, .unit, .unit] fb [] .unit
    let c ← construct sig.id span std.contract [methods.type, fallback.type] [methods, fallback]
    let call ← expr sig.id span .unit (.methodCall std.runContract.id.trait std.runContract.name [] [c.id]) [⟨0⟩]
    pure (c, call) : Builder _).run #[]
  let goal : ProgramPredicate := ⟨.declaration std.runContract.id.trait, contract.type, []⟩
  let selected ← select (callbacks ++ [fb]) goal
  unless selected.goal == goal do throw (.unresolved "RunContract.exec evidence proves a different predicate")
  finishBody sig [⟨⟨0⟩, goal, selected⟩] do
    set nodes
    let invoke ← stmt sig.id span .unit (.expression call.id true)
    let u ← expr sig.id span .unit (.tuple [])
    return [invoke, ← stmt sig.id span .unit (.returnStmt (some u.id))]

/-- Source provenance for the three generated body kinds. Each emitted statement
occupies one consecutive subtree, in the same statement order after publication. -/
def bodyOrigin (m : Module) (d : Declaration) (sourceHash : String) (body : CheckedFunction) :
    Option BodyOrigin := do
  let .generated kind path ← m.publishedOrigin d | none
  guard ([some .runtime, some .sigStringMethod, some .dispatchAdapter].contains d.origin.key.generated)
  return { path := d.origin.span.source.path, hash := sourceHash, item := ".".intercalate path,
           generated := some kind, statementEnds := body.typedBody.roots.toArray.map (·.occurrenceId.index + 1) }

end Solcore.Frontend.Prepared.Dispatch
