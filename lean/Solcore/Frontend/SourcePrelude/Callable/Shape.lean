import Solcore.Frontend.SourceInference.Expression

/-! Arity of checked callables, prior to erasure to a packed function type. -/
namespace Solcore.Frontend.SourcePrelude.Callable
open SourceInference TypeSystem

/-- Function boundaries survive under a product and under a type parameter
instantiated with a callable. Scalar leaves carry no callable information. -/
inductive Shape where
  | unknown
  | parameter (name : String)
  | fields (elements : List Shape)
  | nominal (arguments : List Shape)
  | fn (parameters : List Shape) (result : Shape)
  deriving BEq, Repr, Inhabited

def product : List Shape → Shape
  | [] => .fields []
  | [s] => s
  | s :: t :: rest => .fields [s, product (t :: rest)]

private def written (generics : List String) : Syntax.TypeExpr → Shape
  | ⟨_, .function _ ⟨_,ps⟩ none⟩ => .fn (ps.map (written generics)) (product [])
  | ⟨_, .function _ ⟨_,ps⟩ (some ⟨_,rs⟩)⟩ =>
    .fn (ps.map (written generics)) (product (rs.map (written generics)))
  | ⟨_, .tuple ts⟩ => product (ts.map (written generics))
  | ⟨_, .comptime _ _ inner⟩ => written generics inner
  | ⟨_, .named name none⟩ =>
    let key := name.value.components.head.value
    if name.value.components.tail.isEmpty && generics.contains key then .parameter key else .unknown
  | ⟨_, .named _ (some ⟨_,⟨t,ts⟩⟩)⟩ => .nominal (written generics t :: ts.map (written generics))
  | _ => .unknown
termination_by t => sizeOf t
decreasing_by all_goals decreasing_tactic

def typeParameterNames (s : ProgramFunctionSignature) : List String :=
  (s.source.value.signature.genericParameters.map (fun g => g.elements.toList.map (·.value))).getD [] ++
    s.typeParameterNames

abbrev LambdaShapes := List (Syntax.SourceSpan × Shape)

/-- Source annotations retain the argument boundaries of a callable passed into, or returned by, a closure. -/
def writtenLambda (names : List String) (parameters : Syntax.DelimitedList Syntax.LambdaParameter)
    (result : Option Syntax.TypeExpr) : Shape :=
  .fn (parameters.elements.map fun p => match p.value with
    | .typed _ _ t => written names t
    | _ => .unknown) ((result.map (written names)).getD .unknown)

private def signatureShape (s : ProgramFunctionSignature) : Shape :=
  let sig := s.source.value.signature
  let generics := typeParameterNames s
  let ps := sig.parameters.elements.map fun p => match p.value with
    | .typed _ _ t => written generics t
    | .error => .unknown
  let rs := (sig.returnsClause.map (·.types.elements)).getD []
  if ps.length != s.parameters.length then .fn (s.parameters.map fun _ => .unknown) .unknown
  else .fn ps (product (rs.map fun t => written generics t))

private def substitute (bindings : List (String × Shape)) : Shape → Shape
  | .parameter p => (bindings.lookup p).getD (.parameter p)
  | .fields xs => .fields (xs.map (substitute bindings))
  | .nominal xs => .nominal (xs.map (substitute bindings))
  | .fn ps r => .fn (ps.map (substitute bindings)) (substitute bindings r)
  | .unknown => .unknown
termination_by s => sizeOf s

mutual
private def bindShapes : Shape → Shape → List (String × Shape)
  | .parameter p, value => [(p, value)]
  | .fields xs, .fields ys | .nominal xs, .nominal ys => bindFields xs ys
  | .fn xs r, .fn ys t => bindFields xs ys ++ bindShapes r t
  | _, _ => []
termination_by s _ => sizeOf s
private def bindFields : List Shape → List Shape → List (String × Shape)
  | x::xs, y::ys => bindShapes x y ++ bindFields xs ys
  | _, _ => []
termination_by ss _ => sizeOf ss
end

private def wrong (expected actual : Nat) : Error :=
  .unsupportedExpression s!"SC0203 callable expects {expected} arguments, got {actual}"

mutual
private def mergeShape : Shape → Shape → Except Error Shape
  | .fn ps r, .fn qs t => do
    unless ps.length == qs.length do throw (wrong ps.length qs.length)
    return .fn (← mergeFields ps qs) (← mergeShape r t)
  | .fields xs, .fields ys => return .fields (← mergeFields xs ys)
  | .nominal xs, .nominal ys => return .nominal (← mergeFields xs ys)
  | a, .unknown => return a
  | .unknown, b | .parameter _, b => return b
  | a, _ => return a
termination_by s _ => sizeOf s
private def mergeFields : List Shape → List Shape → Except Error (List Shape)
  | x::xs, y::ys => return (← mergeShape x y) :: (← mergeFields xs ys)
  | [], ys => return ys
  | xs, [] => return xs
termination_by ss _ => sizeOf ss
end

private def compatible (a b : Shape) : Except Error Unit := discard <| mergeShape a b

/-- All occurrences of one source type parameter receive the same callable arity,
including occurrences inside products or a constructor's payload. -/
private def fieldBindings (patterns values : List Shape) : Except Error (List (String × Shape)) := do
  discard <| mergeFields patterns values
  let mut bindings := []
  for (name, shape) in bindFields patterns values do
    let merged ← mergeShape ((bindings.lookup name).getD .unknown) shape
    bindings := (name, merged) :: bindings
  return bindings

def application (callee : Shape) (args : List Shape) : Except Error Shape := do
  let .fn ps r := callee | return .unknown
  unless ps.length == args.length do throw (wrong ps.length args.length)
  return substitute (← fieldBindings ps args) r

private def localAnnotation (wanted : Syntax.SourceSpan) : Nat → Syntax.Statement → Option Shape
  | 0, _ => none
  | fuel+1, stmt => Id.run do
    unless stmt.span.startByte <= wanted.startByte && stmt.span.endByte >= wanted.endByte do return none
    if let .letDecl _ (some t) _ := stmt.value then
      if stmt.span == wanted then return some (written [] t)
    let children : List Syntax.Statement := match stmt.value with
      | .block xs => xs
      | .ifThen _ yes no => yes.value ++ (no.map (fun (b : Syntax.Block) => b.value)).getD []
      | .forLoop _ _ _ _ body | .whileLoop _ body => body.value
      | .matchWith _ cases => cases.value.cases.flatMap (fun (c : Syntax.MatchCase) => c.value.body.value) ++
          (cases.value.defaultBody.map (fun (b : Syntax.Block) => b.value)).getD []
      | _ => []
    return children.findSome? (localAnnotation wanted fuel)

private def annotation (f : ProgramFunctionSignature) (span : Syntax.SourceSpan) : Option Shape :=
  f.source.value.body.value.findSome? (localAnnotation span (f.source.span.length + 1))

private def returned (source : TypedSource) : Nat → StatementId → List ExpressionId
  | 0, _ => []
  | fuel+1, id => Id.run do
    let some s := source.lookupStatement? id | return []
    if let .returnStmt (some value) := s.form then return [value]
    return (Node.statement s).references.flatMap fun child => match child with
      | .statement t => returned source fuel t
      | .expression _ => []

private def unpack : Nat → Shape → List Shape
  | 0, _ => []
  | 1, arg => [arg]
  | n+2, .fields [first, rest] => first :: unpack (n+1) rest
  | n+2, _ => List.replicate (n+2) .unknown

/-- Written payload types distinguish a callable field from a nominal type argument.
Its position need not be that of the parameter it instantiates. -/
private def payload (sigs : ProgramSignatures) (ctor : ProgramDataConstructorId) :
    List String × List Shape := Id.run do
  let some data := sigs.dataType? ctor.dataType | return ([], [])
  let some c := sigs.constructor? ctor | return ([], [])
  let names := (data.source.value.parameters.map (fun g => g.elements.toList.map (·.value))).getD []
  let fields := (c.source.value.fields.map (·.elements)).getD []
  return (names, fields.map (written names))

private def fieldShapes (sigs : ProgramSignatures) (ctor : ProgramDataConstructorId)
    (value : Shape) : List Shape :=
  let (names, fields) := payload sigs ctor
  let args := match value with | .nominal xs => xs | _ => []
  fields.map (substitute (names.zip args))

private def constructedShape (sigs : ProgramSignatures) (ctor : ProgramDataConstructorId)
    (values : List Shape) : Except Error Shape := do
  let (names, fields) := payload sigs ctor
  let bindings ← fieldBindings fields values
  return .nominal (names.map (fun name => (bindings.lookup name).getD .unknown))

/-- Follow the checked prefix program for a nested match. Each instruction consumes
one value and puts its children, in source order, on the front of the stack. -/
private def patternBinding (sigs : ProgramSignatures) (id : Resolved.LocalId)
    (pattern : TypedMatchPattern) (value : Shape) : Option Shape := Id.run do
  let mut stack := [value]
  for instruction in pattern.coverageRow do
    let head := stack.headD .unknown
    let tail := stack.drop 1
    match instruction with
    | .binder b => if b.id == id then return some head else stack := tail
    | .constructor inst _ => stack := fieldShapes sigs inst.constructor head ++ tail
    | .tuple count => stack := unpack count head ++ tail
    | .uint256Word => stack := .unknown :: tail
    | _ => stack := tail
  return none

/-- Reconstruct the arity at an occurrence from the checked identities, binders,
initializers, assignments and function signatures. Erased Ty is never unpacked
to guess how many operands a value accepts. -/
def valueShape (signatures : ProgramSignatures) (enclosing : ProgramFunctionSignature)
    (source : TypedSource) (lambdas : LambdaShapes) : Nat → List ExpressionId → ExpressionId → Except Error Shape
  | 0, _, _ => return .unknown
  | n+1, seen, id => do
    if seen.contains id then return .unknown
    let some node := source.lookupExpression? id | return .unknown
    let next := valueShape signatures enclosing source lambdas n (id :: seen)
    match node.form with
    | .reference _ (.declaration inst) =>
      return ((signatures.functions.find? (·.id == inst.declaration)).map signatureShape).getD .unknown
    | .reference _ (.local b) =>
      let .fn ps _ := signatureShape enclosing | return .unknown
      let mut shape := ps[b.binderIndex]?.getD .unknown
      for row in source.nodes do
        if let .expression {form := .lambda bs _ _, span, ..} := row then
          if let some i := bs.findIdx? (·.id == b) then
            if let some (.fn params _) := lambdas.lookup span then shape := params[i]?.getD .unknown
        if let .statement {form := .matchWith m, ..} := row then
          if let some c := m.cases.find? (fun c => c.pattern.binderIds.contains b) then
            if let some field := patternBinding signatures b c.pattern (← next m.scrutinee) then shape := field
        if let .statement {form := .letDecl binder _, span, ..} := row then
          if binder.id == b then
            if let some declared := annotation enclosing span then shape := declared
        let rhs := match row with
          | .statement {form := .letDecl binder value, ..} => if b == binder.id then value else none
          | .statement {form := .assignValue a _ value, ..} =>
            if a.target.root == b && a.target.projections.isEmpty then some value else none
          | _ => none
        if let some rhs := rhs then
          let other ← next rhs
          compatible shape other
          if other matches .fn .. | .fields .. | .nominal .. then shape := other
      return shape
    | .lambda parameters _ body =>
      let .fn ps result := (lambdas.lookup node.span).getD (.fn (parameters.map fun _ => .unknown) .unknown)
        | return .unknown
      if result != .unknown then return .fn ps result
      let mut inferred := Shape.unknown
      for rhs in body.flatMap (returned source n) do
        let alternate ← next rhs
        compatible inferred alternate
        if inferred == .unknown then inferred := alternate
      return .fn ps inferred
    | .group e => next e
    | .conditional _ yes no =>
      let a ← next yes
      let b ← next no
      compatible a b
      return if a == .unknown then b else a
    | .tuple es => return product (← es.mapM next)
    | .constructor inst es => constructedShape signatures inst.constructor (← es.mapM next)
    | .member base _ index =>
      let some object := source.lookupExpression? base | return .unknown
      let some (owner, _) := Detail.nominalTypeParts? object.type | return .unknown
      let some data := signatures.dataType? owner | return .unknown
      let [ctor] := data.constructors | return .unknown
      return (fieldShapes signatures ctor.id (← next base))[index]?.getD .unknown
    | .call callee args _ => application (← next callee) (← args.mapM next)
    | .methodCall trait "invoke" _ [callee, packed] =>
      unless isBuiltinSumModule trait.moduleId do return .unknown
      let fn ← next callee
      let .fn ps _ := fn | return .unknown
      application fn (unpack ps.length (← next packed))
    | _ => return .unknown

/-- Arity checking of ordinary calls and of values passed as callable arguments. -/
def validate (signatures : ProgramSignatures) (f : ProgramFunctionSignature)
    (source : TypedSource) (lambdas : LambdaShapes := []) : Except Error Unit := do
  let size := source.nodes.length + 1
  let shape := valueShape signatures f source lambdas size []
  let checkReturns (expected : Shape) (statements : List StatementId) : Except Error Unit := do
    if expected != .unknown then
      for rhs in statements.flatMap (returned source size) do compatible expected (← shape rhs)
  if let .fn _ result := signatureShape f then
    let statements := source.roots.filterMap fun | .statement id => some id | _ => none
    checkReturns result statements
  for n in source.nodes do
    if let .statement {span, form := .letDecl _ (some rhs), ..} := n then
      if let some declared := annotation f span then
        if declared != .unknown then compatible declared (← shape rhs)
    if let .expression {form := .lambda _ _ body, span, ..} := n then
      if let some (.fn _ result) := lambdas.lookup span then checkReturns result body
    let .expression e := n | continue
    match e.form with
    | .call .. | .conditional .. | .constructor .. => discard <| shape e.id
    | _ => continue

end Solcore.Frontend.SourcePrelude.Callable
