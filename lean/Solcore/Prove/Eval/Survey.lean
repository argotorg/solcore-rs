import Solcore.Prove.Eval.Survey.Flow

/-! A body-local survey of the evaluator's static guards. An open dictionary, an indirect
callee and a cell that might still be empty are reported separately from a failed static
check. Calls are inspected at their boundary. Their bodies are surveyed at their own entries.
The survey assumes values of the indicated types and a well-scoped invocation. -/

namespace Solcore.Prove.Eval.Survey

open Solcore.Frontend Solcore.Frontend.SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic
open Solcore.TypeSystem

private def whenTrue (p : Bool) (f : Finding) : List Finding := if p then [f] else []

private def generalized (binder : TypedBinder) : Bool :=
  !binder.scheme.quantified.isEmpty || !binder.schemeRequirements.isEmpty

private def checkBinder (ctx : SourceSemantics.Context) (source : TypedSource) (binder : TypedBinder)
    (reason : String) : List Finding :=
  whenTrue ((extendBinder? source.owner ctx binder).isNone) (.refused reason) ++
    whenTrue (source.definedLocalIds.count binder.id > 1) (.conditional reason)

private def assignment (poly : List Resolved.LocalId) (a : AssignmentResolution)
    (op : Syntax.ValueAssignOp) : List Finding :=
  whenTrue (op != .equal) (.refused "compound assignment") ++
  whenTrue (!a.target.projections.isEmpty) (.refused "assignment to a projection") ++
  whenTrue (poly.contains a.target.root) (.refused "assignment to a generalized local")

/-- Probe the actual matcher at a different constructor. Its fields are never inspected
when the constructor identities differ, so unit can stand for each field. -/
private def differentArityStuck (ctx : SourceSemantics.Context) (i : DataConstructorInstantiation)
    (n : Nat) (code : List MatchPatternInstruction) : Bool :=
  ctx.signatures.dataTypes.any fun d => d.id == i.constructor.dataType &&
    d.constructors.any fun c =>
      c.id != i.constructor && c.payloadTypes.length != n &&
      let other := { i with constructor := c.id
                            payloadTypes := c.payloadTypes.map i.parameterSubstitution.apply }
      match matchValues ctx (2 * code.length + 2)
          [.constructed other (List.replicate c.payloadTypes.length .unit)] code with
      | .stuck => true
      | _ => false

private def pattern (ctx : SourceSemantics.Context) (source : TypedSource) (p : TypedMatchPattern) :
    List Finding := Id.run do
  let some arity := rootArity? ctx p.source p.resolution | return [.refused "pattern"]
  let code := matchPatternResolutionInstructions p.resolution arity
  let mut found := whenTrue (skipPatterns (2 * code.length + 2) 1 code != some [])
    (.refused "pattern")
  for (op, index) in code.zipIdx do
    match op with
    | .uint256Word => found := .refused "pattern" :: found
    | .integerLiteral lit res =>
        if (integerLiteralValue? lit res).isNone ||
            !requirementProves ctx res.requirement (ProgramSignatures.builtinIntPredicate res.targetType)
        then found := .refused "pattern" :: found
    | .binder b => found := checkBinder ctx source b "binders of a pattern" ++ found
    | .constructor i n =>
        -- The other constructor of a well-typed scrutinee can have a different arity.
        if differentArityStuck ctx i n (.constructor i n :: (code.drop (index + 1))) then
          found := .conditional "pattern (different constructor arity)" :: found
    | _ => pure ()
  return found

private def forItem (ctx : SourceSemantics.Context) (source : TypedSource) (poly : List Resolved.LocalId) :
    ForItemForm → List Finding
  | .letDecl b _ => checkBinder ctx source b "binder of a let"
  | .assignValue a op _ => assignment poly a op
  | .assignBitNot _ => [.refused "bitwise-not assignment"]
  | .expression _ => []

private def statement (ctx : SourceSemantics.Context) (source : TypedSource) (poly : List Resolved.LocalId) :
    StatementForm → List Finding
  | .letDecl b _ => checkBinder ctx source b "binder of a let"
  | .assignValue a op _ => assignment poly a op
  | .assignBitNot _ => [.refused "bitwise-not assignment"]
  | .matchWith r => r.cases.flatMap fun arm => pattern ctx source arm.pattern
  | .forLoop ini _ post _ => (ini ++ post).flatMap (forItem ctx source poly)
  | .returnStmt _ | .expression .. | .ifThen .. | .block _ | .whileLoop .. |
    .continueStmt | .breakStmt | .assembly .. => []

/-- Inspect the selected implementation, or each implementation compatible with an
assumption at some specialization. Premise goals must determine the head substitution.
The method's dictionary entries must be available from the implementation or dispatch
evidence for assembly without another call-site premise. -/
private def entryChecks (p : Program) (i : ProgramImplementationSignature)
    (name : String) (typeCount dispatchCount : Nat) : List Finding := Id.run do
  let some m := findMethod? i name | return [.conditional "method selection (missing method)"]
  if (findMethodDefinition? p m.id).isNone then return [.conditional "method selection (missing body)"]
  let .declaration id := i.head.trait | return [.refused "method selection"]
  let some t := findTrait? p id | return [.refused "method selection"]
  let dispatch := dispatchPredicates t i m
  let roots := i.head :: i.wherePredicates ++ dispatch
  let determined := implementationSubstitution? i i.head i.wherePredicates
  return whenTrue (m.typeParameters.length != typeCount || dispatch.length != dispatchCount ||
    m.traitMethod.trait != t.id || determined.isNone ||
    !(methodAssumptions t i m).all roots.contains) (.conditional "method selection (entry checks)")

/-- A concrete missing implementation can only be selected if the enclosing body's
other assumptions have some compatible rule at the same specialization. This check
eliminates, for example, an unavailable Add at a type with no Bounded implementation. -/
private def possibleCaller (p : Program) (ctx : SourceSemantics.Context)
    (goal head : ProgramPredicate) : Bool := Id.run do
  let bound := if (TypedTraitResolution.predicateParameters head).isEmpty then
    matchPredicate goal head ⟨[], []⟩ else none
  let rules := p.signatures.resolutionRules
  return ctx.assumptions.all fun given =>
    let specialized := bound.elim given (·.applyPredicate given)
    rules.any fun rule => rule.head.trait == given.trait &&
      TypedTraitResolution.headCanUnify rule specialized

private def method (p : Program) (ctx : SourceSemantics.Context) (name : String) (types : List Ty)
    (owned : List RequirementId) : List Finding := Id.run do
  let fail := [Finding.refused "method selection"]
  let primary :: rest := owned | return fail
  let some row := findRequirement? ctx primary | return fail
  if !requirementValid ctx row then return fail
  if owned.all (fun id => (findRequirement? ctx id).any fun r =>
      (closeEvidence? [] (predicateTraitEvidence r.evidence)).isSome &&
      (TypedTraitResolution.predicateParameters r.predicate).isEmpty) && types.isEmpty then
    return whenTrue ((selectMethod? p ctx [] name types owned).isNone) (.refused "method selection")
  let candidates ← match predicateTraitEvidence row.evidence with
    | .implementation goal (.declaration id) premises =>
        let some i := findImplementation? p id | return fail
        if (implementationSubstitution? i goal (premises.map TraitEvidence.goal)).isNone then return fail
        pure [i]
    | .implementation _ (.builtin _) _ => return fail
    | .assumption goal => pure (p.signatures.implementations.filter fun i =>
        i.head.trait == goal.trait && TypedTraitResolution.headCanUnify i.implRule goal)
  return .dictionary :: candidates.flatMap fun i =>
    let sites := entryChecks p i name types.length rest.length
    if sites.isEmpty || possibleCaller p ctx row.predicate i.head then sites else []

/-- Use a scalar of the node's runtime type for the primitive dispatch checks. -/
private def scalarAt (source : TypedSource) (id : ExpressionId) : Option Value := do
  let node ← source.lookupExpression? id
  match node.form with
  | .integerLiteral lit res | .fromIntegerLiteral lit res => return ← integerLiteralValue? lit res
  | .literal lit => return ← literalValue? lit
  | .stringPrim (.literal bytes) [] => return .string bytes
  | _ => pure ()
  match runtimeType node.type with
  | .constructor (.builtin .word) => some (.word (.ofNatModulo 1))
  | .constructor (.builtin .integer) => some (.integer 1)
  | .constructor (.builtin .bool) => some (.bool true)
  | .constructor (.builtin .unit) => some .unit
  | .constructor (.builtin .string) => some (.string [])
  | _ => none

/-- Check each operand against the primitive's declared runtime type. -/
private def stringPrim (source : TypedSource) (op : StringPrim) (args : List ExpressionId) :
    List Finding := Id.run do
  let why := "string primitive domain"
  if args.length != op.inputs.length then return [.failed why]
  for (id, expected) in args.zip op.inputs do
    let some node := source.lookupExpression? id | return [.failed "expression occurrence"]
    match runtimeType node.type with
    | .parameter _ | .variable _ => return [.conditional why]
    | actual => if actual != expected then return [.failed why]
  return []

private def binary (source : TypedSource) (left : ExpressionId) (op : Syntax.BinaryOp)
    (right : ExpressionId) : List Finding := Id.run do
  let why := "binary operator on these values"
  let some l := scalarAt source left | return [.conditional why]
  let some r := scalarAt source right | return [.conditional why]
  let ty := operandType? source left
  -- Both Boolean values can reach a lazy node. Check its evaluating branch.
  let v := match op, l with
    | .logicalOr, .bool _ => Value.bool false
    | _, _ => l
  return whenTrue ((shortCircuit? op v).isNone &&
    (binaryValue? ty op v r).isNone && (binaryPanic? ty op v r).isNone) (.refused why)

private def builtin (source : TypedSource) (fn : BuiltinFunctionId) (args : List ExpressionId) :
    List Finding := Id.run do
  let why := "builtin function on these values"
  let some vs := args.mapM (scalarAt source) | return [.conditional why]
  if (builtinValue? fn vs).isNone && (builtinFault? fn vs).isNone then return [.refused why]
  if fn == .panic then
    if let [id] := args then
      match (source.lookupExpression? id).map ExpressionNode.form with
      | some (.literal _) | some (.integerLiteral ..) => return []
      | _ => return [.conditional why]
  return []

/-- A literal at a builtin integer type: its value and its requirement. -/
private def builtinLiteral (ctx : SourceSemantics.Context) (lit : Syntax.CoreLiteralValue)
    (res : IntegerLiteralResolution) : List Finding :=
  whenTrue ((integerLiteralValue? lit res).isNone) (.refused "literal outside a builtin integer type") ++
  whenTrue (!requirementProves ctx res.requirement (ProgramSignatures.builtinIntPredicate res.targetType))
    (.failed "literal evidence")

/-- A literal or an `Int.fromInteger` call at a program's type: the `fromInteger` its requirement
selects, decided here when the requirement's evidence closes without the caller's dictionary. -/
private def fromInteger (p : Program) (ctx : SourceSemantics.Context)
    (requirement : RequirementId) (target : TypeSystem.Ty) : List Finding :=
  match findRequirement? ctx requirement with
  | none => [.refused "fromInteger selection"]
  | some row =>
      if (closeEvidence? [] (predicateTraitEvidence row.evidence)).isSome &&
          (TypedTraitResolution.predicateParameters row.predicate).isEmpty then
        whenTrue ((selectFromInteger? p ctx [] requirement target).isNone)
          (.refused "fromInteger selection")
      else [.dictionary]

private def declarationEvidence (ctx : SourceSemantics.Context) (owned : List RequirementId)
    (inst : DeclarationInstantiation) : List Finding :=
  whenTrue (owned.length != inst.predicates.length ||
    !(owned.zip inst.predicates).all (fun (id, goal) => requirementProves ctx id goal))
    (.failed "declaration evidence")

private def expression (p : Program) (ctx : SourceSemantics.Context) (source : TypedSource)
    (poly : List Resolved.LocalId) (directRefs : List ExpressionId) (n : ExpressionNode) : List Finding := Id.run do
  let some owned := ownedRequirements? n.requirements n.coercions
    | return [.failed "requirement layout"]
  let path := whenTrue (!n.coercions.isEmpty) (.refused "coercion")
  let form := match n.form with
    | .index .. => [.refused "index"]
    | .newArray .. | .arrayLength .. | .arrayIndex .. | .arrayLiteral .. | .arraySlice .. |
      .toArray .. | .elementRef .. | .memrefLoad .. | .memrefStore .. => [.refused "memory array"]
    | .reference _ (.local id) =>
        whenTrue (poly.contains id) (.refused "generalized local")
    | .reference _ (.declaration i) =>
        whenTrue (!declarationInstantiationValid ctx i) (.failed "declaration instantiation") ++
        (if directRefs.contains n.id then [] else declarationEvidence ctx owned i)
    | .literal lit => whenTrue ((literalValue? lit).isNone) (.failed "literal")
    | .stringPrim op args => stringPrim source op args
    | .integerLiteral lit res => builtinLiteral ctx lit res
    | .fromIntegerLiteral lit res =>
        if (integerLiteralValue? lit res).isSome || integerLiteralCarrier res.targetType then
          builtinLiteral ctx lit res
        else
          whenTrue ((literalInteger? lit res.rawValue).isNone) (.failed "literal") ++
            fromInteger p ctx res.requirement res.targetType
    | .fromInteger _ target =>
        match owned with
        | [requirement] =>
            if integerLiteralCarrier target then
              whenTrue (!requirementProves ctx requirement
                  (ProgramSignatures.builtinIntPredicate target))
                (.failed "Int.fromInteger evidence") ++
              whenTrue (target.fixedInteger?.isSome)
                (.conditional "an integer outside the range of Int.fromInteger's type")
            else fromInteger p ctx requirement target
        | _ => []
    | .unary op id =>
        if !owned.isEmpty then [.refused "operator method"]
        else match scalarAt source id with
          | some v => whenTrue ((unaryValue? (operandType? source id) op v).isNone)
              (.refused "unary operator on this value")
          | none => [.conditional "unary operator on this value"]
    | .binary l op r => if owned.isEmpty then binary source l op r else [.refused "operator method"]
    | .call _ args (.builtinFunction fn) => builtin source fn args
    | .call callee args (.indirect info) =>
        whenTrue (!info.argumentCoercions.isEmpty) (.refused "coercion") ++
        whenTrue (args.length != info.argumentCount) (.failed "argument count") ++
        (match (source.lookupExpression? callee).map (·.form) with
         | some (.reference _ (.declaration _)) | some (.reference _ (.builtinFunction _)) => []
         | _ => [.conditional "callable value"])
    | .call callee _ (.declaration inst) =>
        whenTrue (!(source.lookupExpression? callee).any (directCallee · inst))
          (.failed "callee of a direct call") ++
        whenTrue (!declarationInstantiationValid ctx inst) (.failed "declaration instantiation") ++
        whenTrue ((functionDefinition? p inst).isNone) (.failed "function instance") ++
        declarationEvidence ctx owned inst
    | .constructor i _ =>
        whenTrue (!constructorInstantiationValid ctx i) (.failed "constructor instantiation")
    | .methodCall _ name types _ => method p ctx name types owned
    | .reference .. | .group _ | .tuple _ | .conditional .. | .member .. |
      .proxy _ | .lambda .. => []
  let badLayout := match n.form with
    | .integerLiteral _ r | .fromIntegerLiteral _ r => owned != [r.requirement]
    | .fromInteger .. => owned.length != 1
    | .literal _ | .stringPrim .. | .reference _ (.local _) | .reference _ (.builtinFunction _) |
      .reference _ (.builtinBoolean _) | .group _ | .tuple _ | .conditional .. |
      .constructor .. | .member .. | .proxy _ | .lambda .. | .call _ _ (.builtinFunction _) |
      .call _ _ (.indirect _) => !owned.isEmpty
    | _ => false
  return path ++ whenTrue badLayout (.failed "requirement layout") ++ form

/-- Scan every typed node once for form and metadata checks. Use the declaration's rigid
parameters and its assumptions when checking a template before specialization. -/
def scanBody (p : Program) (body : BodyDefinition) (params : List TypeParameterId)
    (assumptions : List ProgramPredicate) : List Finding := Id.run do
  let s := body.source
  let ctx := declarationContext p.signatures body.owner params assumptions body.solvedRequirements
  let poly := (s.inputs ++ s.initializedLetBinders).filter generalized |>.map (·.id)
  -- A direct callee's reference is looked up by the call. The call owns its evidence.
  let directRefs := s.nodes.filterMap fun
    | .expression {form := .call id _ (.declaration _), ..} => some id
    | _ => none
  let rules := p.signatures.resolutionRules
  let missingGiven := assumptions.any fun given => !rules.any fun rule =>
    rule.head.trait == given.trait && TypedTraitResolution.headCanUnify rule given
  let mut found := whenTrue missingGiven (.failed "dictionary of a body") ++ flowChecks p.signatures s ++
    whenTrue ((extendBinders? s.owner ctx s.inputs).isNone) (.refused "parameters of a body")
  for n in s.nodes do
    found := (match n with
      | .expression e => expression p ctx s poly directRefs e
      | .statement st => statement ctx s poly st.form) ++ found
  return found.eraseDups

/-- A required trait with no implementation head in this catalog excludes every
closed dictionary, independently of how the type parameters are specialized. -/
theorem not_covers_of_absent_trait {ctx : SourceSemantics.Context} {q : ProgramPredicate}
    (needed : q ∈ ctx.assumptions)
    (absent : ∀ r ∈ ctx.signatures.resolutionRules, r.head.trait ≠ q.trait)
    (dict : EvidenceEnvironment) : ¬dict.Covers ctx := by
  intro covers
  obtain ⟨tree, found⟩ := covers.2 q needed
  cases covers.1 q tree found with
  | assumption mem => exact List.not_mem_nil mem
  | implementation member _ head _ =>
      cases head with
      | intro subst _ eq _ => exact absent _ member (congrArg (·.trait) eq)

/-- In particular the body has no successful invocation under that catalog. -/
theorem not_invokes_of_absent_trait {p : Program} {b : BodyInstance} {q : ProgramPredicate}
    (needed : q ∈ b.context.assumptions)
    (absent : ∀ r ∈ b.context.signatures.resolutionRules, r.head.trait ≠ q.trait)
    {dict h args v h'} : ¬BodyInvokes p b dict h args v h' := by
  intro invokes
  cases invokes with
  | returned covers | unit covers => exact not_covers_of_absent_trait needed absent dict covers

def scanFunction (p : Program) (d : FunctionDefinition) : List Finding :=
  match p.signatures.functions.find? (·.id == d.body.owner) with
  | none => [.failed "function instance"]
  | some sig => scanBody p d.body sig.scheme.parameters sig.scheme.predicates

def scanMethod (p : Program) (d : MethodDefinition) : List Finding := Id.run do
  let some i := findImplementation? p d.body.owner | return [.refused "method selection"]
  let some m := i.methods.find? (·.id == d.id) | return [.refused "method selection"]
  let assumptions := match i.head.trait with
    | .declaration id => (findTrait? p id).map (methodAssumptions · i m)
    | .builtin _ => some (i.wherePredicates ++ m.wherePredicates)
  let some goals := assumptions | return [.refused "method selection"]
  return scanBody p d.body (i.parameters ++ m.typeParameters) goals

end Solcore.Prove.Eval.Survey
