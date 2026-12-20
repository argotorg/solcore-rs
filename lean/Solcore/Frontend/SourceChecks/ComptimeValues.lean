import Solcore.Frontend.SourceChecks.ComptimeAssignment
import Solcore.SourceSemantics.Staging.Classification

/-! `SC0240`, `SC0241` and `SC0242` flag a runtime value where a compile-time value is required.
Classification follows the Rust compiler's comptime checker (`check_stmt`, `classify_expr`,
`classify_call`).

A value is known while compiling (a literal, a named function or constructor, a parameter
or `let` of `comptime` type), known only at run time (a parameter that is not, an array), or
left to a later stage (a builtin named as a value, a binding before its value is known). A value
made of others is run-time when one of them is, left when one of them is, and known otherwise;
so is the result of a call of a function or a trait method. Found here, on the typed body:
- `SC0241`, a `let` declared `comptime` or at a type known only while compiling, whose
  initializer is run-time;
- `SC0240`, a run-time argument at a `comptime` parameter of a function, a trait method or a
  builtin, unless one of the callee's `comptime` parameters is of a type that names a type
  parameter, and any run-time argument of a callee whose result is of `comptime` type, whose
  result is then known from its other arguments;
- `SC0242`, a run-time value returned, by `return` or as the last expression of a statement
  list, from a function or lambda whose result is of `comptime` type.

The Rust compiler also treats a call of a function that its evaluator cannot run (a loop, contract
storage, assembly it does not interpret, or such a callee) as run-time, and refuses a run-time
argument where a callee passes that parameter on to a generic `comptime` one. Both checks require
other functions' bodies, so this single-body check omits them. -/
namespace Solcore.Frontend.SourceChecks.ComptimeValues
open Syntax SourceInference TypeSystem

/-- When a value is known. -/
inductive Value where
  | comptime
  | runtime
  | deferred
  deriving BEq, Inhabited

/-- Run-time when one of `values` is, left to a later stage when one of them is, else known
while compiling. -/
def Value.all (values : List Value) : Value :=
  if values.contains .runtime then .runtime
  else if values.contains .deferred then .deferred
  else .comptime

/-- Whether a type parameter occurs in the type. -/
def mentionsParameter : Ty → Bool
  | .parameter _ => true
  | .application f a | .function f a | .product f a | .mapping f a =>
    mentionsParameter f || mentionsParameter a
  | .proxy t | .comptime t => mentionsParameter t
  | _ => false

/-- What a callee's signature says of one parameter. -/
structure Parameter where
  name : String
  comptime : Bool
  generic : Bool

/-- What a callee's signature says for these checks. -/
structure Callee where
  name : String
  parameters : List Parameter
  resultComptime : Bool

private def parameter (environment : ProgramEnvironment) (p : ProgramFunctionParameter) :
    Parameter :=
  ⟨p.name, p.comptime || ComptimeAssignment.stagedType environment p.type,
    p.comptime && mentionsParameter p.type⟩

/-- A result of `comptime` type: written `comptime`, or one type known only while compiling. -/
private def resultComptime (environment : ProgramEnvironment) (marked : Bool) :
    List Ty → Bool
  | [type] => marked || ComptimeAssignment.stagedType environment type
  | _ => marked

private def functionCallee? (ctx : Context) (id : Resolved.DeclarationId) : Option Callee :=
  (ctx.signatures.functions.find? (·.id == id)).map fun s =>
    ⟨s.name, s.parameters.map (parameter ctx.environment),
      resultComptime ctx.environment s.returnComptime s.returnTypes⟩

private def methodCallee? (ctx : Context) (trait : Resolved.DeclarationId) (method : String) :
    Option Callee := do
  let t ← ctx.signatures.traits.find? (·.id == trait)
  let m ← t.methods.find? (·.name == method)
  pure ⟨s!"{t.name}.{m.name}", m.parameters.map (parameter ctx.environment),
    resultComptime ctx.environment m.returnComptime m.returnTypes⟩

/-- Builtins whose parameters or result the Rust compiler reads at compile time. -/
private def builtinCallee? : BuiltinFunctionId → Option Callee
  | .wordToInteger => some ⟨"wordToInteger", [⟨"x", false, false⟩], true⟩
  | .wordFromInteger => some ⟨"wordFromInteger", [⟨"x", true, false⟩], true⟩
  | .integerAdd | .integerSub | .integerMul | .integerLt | .integerEq =>
    some ⟨"integer primitive", [⟨"lhs", true, false⟩, ⟨"rhs", true, false⟩], true⟩
  | _ => none

/-- The binders a pattern names. -/
private def patternBinders : MatchPatternResolution → List TypedBinder
  | .binder binder => [binder]
  | .constructor _ is | .tuple is | .uint256Word is | .integerLiteralVia _ _ is =>
    is.flatMap SourceSemantics.Staging.instructionBinders
  | _ => []

/-- Whether each written binder is declared `comptime` or at a type known only while compiling,
by the span of its name: the function's parameters, `let`s and lambda parameters. -/
def declarations (ctx : Context) (source : FunctionDecl) (tree : Action) :
    List (SourceSpan × Bool) :=
  let written := ComptimeAssignment.written ctx source
  let parameters := source.value.signature.parameters.elements.filterMap fun p =>
    match p.value with
    | .typed marker name type => some (name.span, written name (some type) marker.isSome)
    | .error => none
  parameters ++ tree.collect (fun _ a => match a with
    | .declare _ name type _ => [(name.span, written name type false)]
    | .lambda _ ps _ => ps.filterMap fun p => match p.value with
      | .typed marker name type => some (name.span, written name (some type) marker.isSome)
      | .inferred name => some (name.span, false)
      | .error => none
    | _ => []) false

structure State where
  values : List (Resolved.LocalId × Value) := []
  diagnostics : Array Diagnostic := #[]

private abbrev M := StateM State

private def bindValue (binder : Resolved.LocalId) (value : Value) : M Unit :=
  modify fun s => { s with values := (binder, value) :: s.values }

private def valueOf (binder : Resolved.LocalId) : M Value := do
  pure ((((← get).values.find? (·.1 == binder)).map (·.2)).getD .deferred)

/-- Report at the span, when the occurrence has one. -/
private def report (code : String) (span : Option SourceSpan) (message : String) : M Unit :=
  match span with
  | some span =>
    modify fun s => { s with diagnostics := s.diagnostics.push ⟨code, span, message, none, []⟩ }
  | none => pure ()

/-- The function or lambda whose body is read: its name in a message, and whether its result is
of `comptime` type. -/
private structure Frame where
  context : String
  resultComptime : Bool

section
variable (ctx : Context) (source : TypedSource) (declared : List (SourceSpan × Bool))

private def spanOf (id : ExpressionId) : Option SourceSpan :=
  (source.lookupExpression? id).map (·.span)

/-- Whether a binder is declared `comptime` or at a type known only while compiling. -/
private def declaredComptime (binder : TypedBinder) : Bool :=
  match binder.span.bind fun span => (declared.find? (·.1 == span)).map (·.2) with
  | some written => written
  | none => binder.comptime || binder.comptimeLocal

private def call (callee : Callee) (arguments : List ExpressionId) (values : List Value) :
    M Value := do
  let skip := callee.parameters.any fun p => p.comptime && p.generic
  let passed := (arguments.zip values).zip callee.parameters
  for ((argument, value), p) in passed do
    if p.comptime && value == .runtime && !skip then
      report "SC0240" (spanOf source argument)
        s!"runtime value passed to comptime parameter '{p.name}' of '{callee.name}'"
  if !callee.resultComptime then return Value.all values
  for ((argument, value), p) in passed do
    if value == .runtime && !p.comptime then
      report "SC0240" (spanOf source argument)
        s!"runtime value passed to parameter '{p.name}' of '{callee.name}', whose result is comptime"
  return Value.all (values.filter (· != .runtime))

private def returned (frame : Frame) (span : Option SourceSpan) (value : Value) : M Unit :=
  if frame.resultComptime && value == .runtime then
    report "SC0242" span s!"{frame.context}: function with a comptime result returns a runtime expression"
  else pure ()

private def letDeclared (binder : TypedBinder) (initializer : Option ExpressionId)
    (value : Value) : M Unit := do
  let comptime := declaredComptime declared binder
  if comptime && value == .runtime then
    if let some e := initializer then
      report "SC0241" (spanOf source e)
        s!"comptime let '{binder.name}' is bound to a runtime expression"
  bindValue binder.id (if comptime && value != .runtime then .comptime else value)

/-- The last statement of a list is its tail. -/
private def sequence (visit : Bool → StatementId → M Unit) (statements : List StatementId) :
    M Unit :=
  statements.zipIdx.forM fun (s, i) => visit (i + 1 == statements.length) s

mutual
  private def expression (frame : Frame) (fuel : Nat) (id : ExpressionId) : M Value :=
    match fuel with
    | 0 => pure .deferred
    | fuel + 1 => do
      let some node := source.lookupExpression? id | pure .deferred
      let all := fun (es : List ExpressionId) => do
        return Value.all (← es.mapM (expression frame fuel))
      match node.form with
      | .literal _ | .integerLiteral _ _ | .fromIntegerLiteral _ _ | .proxy _ => pure .comptime
      | .reference _ (.local binder) => valueOf binder
      | .reference _ (.declaration _) | .reference _ (.builtinBoolean _) => pure .comptime
      | .reference _ (.builtinFunction _) => pure .deferred
      | .group inner | .unary _ inner | .member inner _ _ | .arrayLength inner
      | .memrefLoad inner | .toArray _ inner | .fromInteger inner _ => expression frame fuel inner
      | .tuple es | .constructor _ es | .stringPrim _ es => all es
      | .binary l _ r | .index l r | .arrayIndex l r | .elementRef l r | .memrefStore l r =>
        all [l, r]
      | .conditional c t e => all [c, t, e]
      | .arraySlice base start stop => all (base :: start.toList ++ stop.toList)
      | .newArray _ length => do let _ ← expression frame fuel length; pure .runtime
      | .arrayLiteral _ es => do let _ ← all es; pure .runtime
      | .lambda parameters returnType body => do
        let inner : Frame :=
          ⟨"lambda", ComptimeAssignment.stagedType ctx.environment returnType⟩
        for p in parameters do
          bindValue p.id (if declaredComptime declared p || inner.resultComptime then .comptime
            else .runtime)
        sequence (fun tail s => statement inner tail fuel s) body
        pure .comptime
      | .call callee arguments resolution => do
        let values ← arguments.mapM (expression frame fuel)
        match resolution with
        | .declaration instantiation =>
          match functionCallee? ctx instantiation.declaration with
          | some c => call source c arguments values
          | none => pure (Value.all values)
        | .builtinFunction f =>
          match builtinCallee? f with
          | some c => call source c arguments values
          | none => pure (Value.all values)
        | .indirect _ => do
          let v ← expression frame fuel callee
          pure (Value.all (values ++ [v]))
      | .methodCall trait method _ arguments => do
        let values ← arguments.mapM (expression frame fuel)
        match methodCallee? ctx trait method with
        | some c => call source c arguments values
        | none => pure (Value.all values)
  termination_by fuel

  private def statement (frame : Frame) (tail : Bool) (fuel : Nat) (id : StatementId) : M Unit :=
    match fuel with
    | 0 => pure ()
    | fuel + 1 => do
      let some node := source.lookupStatement? id | pure ()
      let body := fun (ss : List StatementId) => sequence (fun t s => statement frame t fuel s) ss
      let item := fun (item : ForItemForm) => match item with
        | .letDecl binder initializer => do
          let v ← match initializer with
            | some e => expression frame fuel e
            | none => pure .deferred
          letDeclared source declared binder initializer v
        | .expression e => do let _ ← expression frame fuel e
        | .assignValue a _ value => do
          let v ← expression frame fuel value
          if a.target.projections.isEmpty then bindValue a.target.root v
        | .assignBitNot _ => pure ()
      match node.form with
      | .letDecl binder initializer => item (.letDecl binder initializer)
      | .returnStmt (some e) => do returned frame (spanOf source e) (← expression frame fuel e)
      | .returnStmt none => pure ()
      | .expression e _ => do
        let v ← expression frame fuel e
        if tail then returned frame (spanOf source e) v
      | .assignValue a op value => item (.assignValue a op value)
      | .assignBitNot _ => pure ()
      | .ifThen c t e => do
        let _ ← expression frame fuel c
        body t
        body (e.getD [])
      | .block b => body b
      | .matchWith r => do
        let (whole, parts) ← match r.parts with
          | [] => do pure (← expression frame fuel r.scrutinee, [])
          | ps => do
            let vs ← ps.mapM (expression frame fuel)
            pure (Value.all vs, vs)
        for c in r.cases do
          match SourceSemantics.Staging.patternComponents c.pattern.resolution parts.length with
          | some components =>
            for (v, component) in parts.zip components do
              for b in component.flatMap SourceSemantics.Staging.instructionBinders do
                bindValue b.id v
          | none => for b in patternBinders c.pattern.resolution do bindValue b.id whole
          body c.body
        body (r.defaultBody.getD [])
      | .forLoop initializer c post b => do
        initializer.forM item
        let _ ← expression frame fuel c
        body b
        post.forM item
      | .whileLoop c b => do let _ ← expression frame fuel c; body b
      | .breakStmt | .continueStmt | .assembly _ _ => pure ()
  termination_by fuel
end

end

/-- Every run-time value of the typed body where the compiler must know one. -/
def check (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : TypedSource) :
    List Diagnostic :=
  let declared := declarations ctx source tree
  let result := source.value.signature.returnsClause.map (·.types.elements) |>.getD []
  let resultTypes := result.filterMap fun t =>
    (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption
  let marked := (ctx.signatures.functions.find? (·.id == typed.owner)).any (·.returnComptime)
  let frame : Frame := ⟨source.value.signature.name.value,
    resultComptime ctx.environment marked resultTypes⟩
  let fuel := typed.nodes.length + 1
  let run : M Unit := do
    -- A parameter is known while compiling when it is declared so, when its type is one known
    -- only while compiling (`integer`, `string`), or when the function's result is.
    for input in typed.inputs do
      bindValue input.id (if declaredComptime declared input ||
          ComptimeAssignment.stagedType ctx.environment input.scheme.body || frame.resultComptime
        then .comptime else .runtime)
    typed.roots.zipIdx.forM fun (root, i) => match root with
      | .statement s => statement ctx typed declared frame (i + 1 == typed.roots.length) fuel s
      | .expression e => do
        let v ← expression ctx typed declared frame fuel e
        if i + 1 == typed.roots.length then returned frame (spanOf typed e) v
  (run.run {}).2.diagnostics.toList

end Solcore.Frontend.SourceChecks.ComptimeValues
