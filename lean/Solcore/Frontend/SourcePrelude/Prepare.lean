import Solcore.Frontend.SourcePrelude.Strings
import Solcore.Frontend.SourcePrelude.Callable

/-! Contextual source forms for the full-source body checker. -/
namespace Solcore.Frontend.SourcePrelude.Prepare
open SourceInference TypeSystem

structure Sites where
  scopedCalls : Bool := false
  lambdas : Callable.LambdaShapes := []
  /-- The callable shape of a lambda's written parameter and result types. -/
  lambdaShape : Syntax.DelimitedList Syntax.LambdaParameter → Option Syntax.TypeExpr → Callable.Shape :=
    fun _ _ => .unknown
  literals : List (String × String) := []
  applications : List (Syntax.SourceSpan × Nat) := []

private abbrev M := StateM Sites

private def elements (f : Syntax.Expr → M Syntax.Expr) (xs : Syntax.DelimitedList Syntax.Expr) :
    M (Syntax.DelimitedList Syntax.Expr) := do return {xs with elements := ← xs.elements.mapM f}

/-- Each literal gets its surrounding expected type before selecting its conversion. -/
private def literal (span : Syntax.SourceSpan) (spelling : String) : M Syntax.ExprValue := do
  let name := "$solcore$string$" ++ toString (← get).literals.length
  modify fun s => {s with literals := (name, spelling) :: s.literals}
  return .identifier ⟨span,name⟩

private def application (generic : List String) (span : Syntax.SourceSpan) (callee : Syntax.Expr)
    (args : Syntax.DelimitedList Syntax.Expr) : M Syntax.ExprValue := do
  if let some name := Detail.calleeIdentifier? callee then
    if generic.contains name then
      let receiver : Syntax.Expr := ⟨callee.span,.identifier ⟨callee.span,"invokable"⟩⟩
      let invoke : Syntax.Expr := ⟨callee.span,.field receiver callee.span ⟨callee.span,"invoke"⟩⟩
      let packed := match args.elements with
        | [x] => x
        | xs => ⟨args.span,.tuple {args with elements := xs}⟩
      modify fun s => {s with applications := (span,args.elements.length) :: s.applications}
      return .call invoke {args with elements := [callee,packed]}
  return .call callee args

private def patternNames : Syntax.Pattern → List String
  | ⟨_, .binder name⟩ => [name.value]
  | ⟨_, .constructor _ _ _ (some ⟨_,⟨first,rest⟩⟩)⟩ => patternNames first ++ rest.flatMap patternNames
  | ⟨_, .group p⟩ => patternNames p
  | ⟨_, .tuple ⟨_,ps⟩⟩ => ps.flatMap patternNames
  | _ => []
termination_by p => sizeOf p
decreasing_by all_goals decreasing_tactic

private def enterBindings (visible bound : List String) : M (List String) := do
  let remaining := visible.filter (!bound.contains ·)
  return if (← get).scopedCalls then bound ++ remaining else remaining

mutual
private def expression (generic : List String) : Nat → Syntax.Expr → M Syntax.Expr
  | 0, e => return e
  | n+1, e => do
    let sub := expression generic n
    let v : Syntax.ExprValue ← match e.value with
      | .literal ⟨_, .string s⟩ => literal e.span s
      | .dotConstructor d name args => pure (.dotConstructor d name (← args.mapM (elements sub)))
      | .lambda key ps ty body =>
        modify fun s => {s with lambdas := (e.span, s.lambdaShape ps ty) :: s.lambdas}
        let shadowed := ps.elements.filterMap fun p => match p.value with
          | .typed _ name _ | .inferred name => some name.value
          | .error => none
        let visible ← enterBindings generic shadowed
        pure (.lambda key ps ty {body with value := ← statements visible n body.value})
      | .unary op x => pure (.unary op (← sub x))
      | .binary x op y => pure (.binary (← sub x) op (← sub y))
      | .index x b i => pure (.index (← sub x) b (← sub i))
      | .call callee args => application generic e.span (← sub callee) (← elements sub args)
      | .field x dot name => pure (.field (← sub x) dot name)
      | .conditional x q y c z => pure (.conditional (← sub x) q (← sub y) c (← sub z))
      | .group x => pure (.group (← sub x))
      | .tuple xs => pure (.tuple (← elements sub xs))
      | .array xs => pure (.array (← elements sub xs))
      | .newArray k t x => pure (.newArray k t (← sub x))
      | .slice x b y c z => pure (.slice (← sub x) b (← y.mapM sub) c (← z.mapM sub))
      | v => pure v
    return {e with value := v}

private def forItem (generic : List String) : Nat → Syntax.ForItem → M Syntax.ForItem
  | 0, i => return i
  | n+1, i => do
    let sub := expression generic n
    let v : Syntax.ForItemValue ← match i.value with
      | .expression e => pure (.expression (← sub e))
      | .letDecl name t init => pure (.letDecl name t (← init.mapM sub))
      | .assignValue x op y => pure (.assignValue (← sub x) op (← sub y))
      | .assignBitNot x op => pure (.assignBitNot (← sub x) op)
    return {i with value := v}

private def statements (generic : List String) : Nat → List Syntax.Statement → M (List Syntax.Statement)
  | 0, ss => return ss
  | n+1, ss => do
    let mut visible := generic
    let mut result := []
    for s in ss do
      let generic := visible
      let exp := expression generic n
      let block := fun (b : Syntax.Block) => do return {b with value := ← statements generic n b.value}
      let v : Syntax.StatementValue ← match s.value with
        | .letDecl name t init => pure (.letDecl name t (← init.mapM exp))
        | .returnStmt x => pure (.returnStmt (← x.mapM exp))
        | .expression x semi => pure (.expression (← exp x) semi)
        | .assignValue x op y => pure (.assignValue (← exp x) op (← exp y))
        | .assignBitNot x op => pure (.assignBitNot (← exp x) op)
        | .matchWith xs arms => do
          let xs := {xs with elements := ⟨← exp xs.elements.head, ← xs.elements.tail.mapM exp⟩}
          let cases ← arms.value.cases.mapM fun c => do
            let names ← enterBindings generic (patternNames c.value.pattern)
            let body := {c.value.body with value := ← statements names n c.value.body.value}
            return {c with value := {c.value with body}}
          let arms := {arms with value := {cases, defaultBody := ← arms.value.defaultBody.mapM block}}
          pure (.matchWith xs arms)
        | .forLoop key start cond post b => pure (.forLoop key (← start.mapM (forItem generic n))
            (← exp cond) (← post.mapM (forItem generic n)) (← block b))
        | .whileLoop cond b => pure (.whileLoop (← exp cond) (← block b))
        | .ifThen cond yes no => pure (.ifThen (← exp cond) (← block yes) (← no.mapM block))
        | .block b => pure (.block (← statements generic n b))
        | v => pure v
      result := {s with value := v} :: result
      if let .letDecl name _ init := s.value then
        let alias := init.bind Detail.calleeIdentifier?
        visible := visible.erase name.value
        if alias.any generic.contains || (← get).scopedCalls then visible := name.value :: visible
    return result.reverse
end

/-- Prepare the current body. Contextual holes do not consume any source local
number and do not become inputs of the finished body. -/
def body (fuel : Nat) (signatures : ProgramSignatures) (aliases : Callable.Aliases)
    (f : ProgramFunctionSignature) : List Syntax.Statement × Sites := Id.run do
  let trait := signatures.traits.find? fun t => isBuiltinSumModule t.id.moduleId && t.name == "invokable"
  let scopedCalls := trait.any fun t => f.scheme.predicates.any (·.trait == .declaration t.id) ||
    signatures.implementations.any (fun i => i.head.trait == .declaration t.id && !isBuiltinSumModule i.id.moduleId)
  let names := if scopedCalls then f.parameters.map (·.name) else []
  return (statements names fuel f.source.value.body.value).run {
    scopedCalls, lambdaShape := Callable.writtenLambda aliases f.id.moduleId (Callable.typeParameterNames f)}

/-- Give each contextual literal a fresh type until its expected type is known. -/
def start (sites : Sites) (context : Context) (state : State) : State := Id.run do
  let trait := context.signatures.traits.find? fun t => isBuiltinSumModule t.id.moduleId && t.name == "invokable"
  let mut out := state
  for ((name,_),i) in sites.literals.zipIdx do
    let (type, next) := out.fresh
    let id : Resolved.LocalId := ⟨(trait.map (·.id)).getD state.owner, i⟩
    let b : TypedBinder := {id, name, scheme := .mono type}
    out := {next with locals := (name,b.scheme) :: next.locals, localBinders := b :: next.localBinders}
  return out

/-- Replace the temporary references before graph, ownership and formation checks.
Keep each occurrence identity and its trailing coercions. -/
def finish (context : Context) (sites : Sites) (state : State) : Except Error State := do
  if sites.literals.isEmpty then return state
  let mut out := state
  for node in state.nodes do
    let .expression e := node | continue
    let .reference name (.local _) := e.form | continue
    let some spelling := sites.literals.lookup name | continue
    let target := (e.coercions.head?.map (·.source)).getD e.type
    let (before, after) := out.nodes.span (·.id != .expression e.id)
    let (_, emitted) ← Strings.literal context e.span e.id spelling (some target) {out with nodes := []}
    let emitted := emitted.modifyExpressionNode e.id fun n => {n with
      type := e.type, coercions := e.coercions, requirements := n.requirements ++ e.requirements}
    out := {emitted with nodes := before ++ emitted.nodes ++ after.drop 1}
  return {out with
    locals := out.locals.filter (fun (name,_) => (sites.literals.lookup name).isNone)
    localBinders := out.localBinders.filter (fun b => (sites.literals.lookup b.name).isNone)}

/-- A shadow can replace an abstract parameter with a concrete function. Its written
operand count must still match the selected declaration even when packing erases it. -/
def checkApplications (aliases : Callable.Aliases) (sigs : ProgramSignatures) (f : ProgramFunctionSignature)
    (source : TypedSource) (sites : Sites) : Except Error Unit := do
  if sites.applications.isEmpty then return
  for node in source.nodes do
    let .expression e := node | continue
    let .methodCall trait "invoke" _ [receiver,_] := e.form | continue
    unless isBuiltinSumModule trait.moduleId do continue
    let some written := sites.applications.lookup e.span | continue
    if let .fn ps _ ← Callable.valueShape aliases sigs f source sites.lambdas (source.nodes.length + 1) []
        receiver then
      unless ps.length == written do
        throw (.unsupportedExpression s!"SC0203 callable expects {ps.length} arguments, got {written}")

end Solcore.Frontend.SourcePrelude.Prepare
