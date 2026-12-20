import Solcore.Frontend.SourceInference.SourceProxy
import Solcore.Frontend.SourceInference.Resolution
import Solcore.Frontend.SourceTypeIdentity.Functions
import Solcore.Frontend.SourcePrelude.Intrinsics
import Solcore.Syntax.Lexer.Scan

namespace Solcore.Frontend.SourcePrelude.Strings
open SourceInference TypeSystem

private def preludeStr? (context : Context) : Option ProgramTraitSignature :=
  context.signatures.traits.find? fun t => isBuiltinSumModule t.id.moduleId && t.name == "Str"

/-- A pending conversion shares ordinary method inference and requirement ownership.
Its result can be constrained by later uses before the default string type is chosen. -/
def literal (context : Context) (span : Syntax.SourceSpan) (id : ExpressionId) (spelling : String)
    (expected : Option Ty) (state : State) : Except Error (InferredExpression × State) := do
  let '"' :: chars := spelling.toList | throw (.unsupportedLiteral spelling)
  let .closed _ _ bytes [] := Syntax.Lexer.scanQuotedString 0 chars | throw (.unsupportedLiteral spelling)
  let some trait := preludeStr? context | throw (.unsupportedLiteral "string without the prelude Str")
  let (target, state) := match expected with
    | some target => (state.resolve target, state)
    | none => state.fresh
  let (raw, state) := state.allocateExpressionId
  let state := state.recordNode (.expression {
    id := raw, span, type := .string, form := .stringPrim (.literal bytes.toUTF8.toList) [] })
  return (⟨id, target⟩, state.recordNode (.expression {
    id, span, type := target, form := .methodCall trait.id "fromString" [] [raw] }))

private def memoryCtor? (context : Context) (target : Ty) : Option DataConstructorInstantiation := do
  let decl ← SourceTypeItem.memory.declaration? context.environment
  guard (target == .nominal decl.id [.string])
  let data ← context.signatures.dataType? decl.id
  let [ctor] := data.constructors | none
  let inst := Detail.instantiateDataConstructor data ctor [.string]
  guard (inst.payloadTypes == [.word] && inst.resultType == target)
  return inst

/-- Lower both explicit and implicit conversions after expected-type propagation.
An ordinary Str implementation retains its method call and its evidence row.
Builtin conversions consume their row and retain all evidence owned by the operand. -/
def finish (context : Context) (state : State) : Except Error State := do
  let some trait := preludeStr? context | return state
  let mut out := state
  for node in state.nodes do
    let .expression n := node | continue
    let .methodCall id "fromString" [] [arg] := n.form | continue
    unless id == trait.id do continue
    let existing := n.requirements.findSome? fun q =>
      out.requirements.find? fun r => r.id == q && r.predicate.trait == .declaration trait.id
    let more := n.requirements.filter fun q => !existing.any (·.id == q)
    let targetType := existing.map (·.predicate.subject) |>.getD ((n.coercions.head?.map (·.source)).getD n.type)
    let mut target := out.resolve targetType
    if target matches .variable _ then
      out ← Detail.unify out target .string
      target := .string
    let goal : ProgramPredicate := ⟨.declaration trait.id, target, []⟩
    let given := Detail.requirementAssumption? context out goal
    if !given && target == .string then
      let some (.expression raw) := out.nodes.find? (·.id == .expression arg)
        | throw (.missingChild (.expression n.id) (.expression arg))
      out := {out with nodes := out.nodes.filter (·.id != .expression arg)}
      out := out.modifyExpressionNode n.id fun _ => {raw with
        id := n.id, type := n.type, requirements := raw.requirements ++ more
        coercions := raw.coercions ++ n.coercions}
    else if let some ctor := (if given then none else memoryCtor? context target) then
      let (alloc, next) := out.allocateExpressionId
      out := next.recordNode (.expression {id := alloc, span := n.span, type := .word, form := .stringPrim .allocWord [arg]})
      out := out.modifyExpressionNode n.id fun v => {v with form := .constructor ctor [alloc], requirements := more}
    else
      if existing.isNone then
        let (q, next) := out.addRequirementWithId goal
        out := next.modifyExpressionNode n.id fun v => {v with requirements := q :: more}
      continue
    if let some row := existing then
      out := {out with requirements := out.requirements.filter (·.id != row.id)}
  return out

/-- These are identities in the root standard module. A same-spelled user function
or implementation method is always checked by the ordinary body checker. -/
def intrinsic? (env : ProgramEnvironment) (f : ProgramFunctionSignature) : Option StringPrim := do
  guard (env.profile == .fullSource && f.method.isNone)
  let decl ← env.standardFunction? ["std"] f.name
  guard (decl.id == f.id)
  stringIntrinsic? f.name

/-- Build an ordinary declaration body for a designated intrinsic. Its function identity
and parameter binders are shared by a direct call and a function value. -/
def wrapper (env : ProgramEnvironment) (f : ProgramFunctionSignature) (op : StringPrim) : Except Error CheckedFunction := do
  unless intrinsic? env f == some op && f.scheme.parameters.isEmpty &&
      f.declaredPredicates.isEmpty && f.scheme.predicates.isEmpty &&
      f.scheme.body == .function (Ty.productMany op.inputs) op.result &&
      f.parameterTypes == op.inputs && f.returnTypes == [op.result] &&
      f.parameterComptime.all id && !f.returnComptime do
    throw (.unsupportedExpression s!"malformed std intrinsic {f.name}")
  let inputs := f.parameters.zipIdx.map fun (p, i) =>
    ({id := ⟨f.id, i⟩, name := p.name, scheme := .mono p.type, comptime := p.comptime} : TypedBinder)
  let root : StatementId := ⟨⟨f.id, 0⟩⟩
  let expr := fun i => (⟨⟨f.id, i⟩⟩ : ExpressionId)
  let span := f.source.span
  let refs := inputs.zipIdx.map fun (b, i) => Node.expression {
    id := expr (2+i), span, type := b.scheme.body, form := .reference b.name (.local b.id) }
  let source : TypedSource := { owner := f.id, inputs, roots := [.statement root], nodes := [
    .statement ⟨root, span, op.result, .returnStmt (some (expr 1))⟩,
    .expression {id := expr 1, span, type := op.result, form := .stringPrim op (inputs.zipIdx.map fun (_, i) => expr (2+i))}] ++ refs }
  return {declaration := f.id, type := f.scheme.body, inferredBodyType := op.result, substitution := .empty
          solvedRequirements := [], typedBody := source}

end Solcore.Frontend.SourcePrelude.Strings
