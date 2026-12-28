import Solcore.Prove.Tactic.Run

/-! `solcore_trace`: run a body at type variables, reading its ids from the body.

`solcore_prepare` runs a body at closed type arguments. A law for every admitted type argument
states its body as a term over type variables (`fooBody p t`), so its static checks need not
reduce. `solcore_trace` closes a goal `CallOutcome (invokeBody p B ev args) h result state` for
such a body: it reads `B`'s statements, expressions, match arms and binders from the body itself
(`sites`, as `solcore_prepare` does), states each lookup and each static check the run makes, and
runs the body with them.

A static check is proved by reduction when it reduces at the type variables, and otherwise by a
hypothesis of the same statement (up to definitional unfolding), so a law states as premises just
the checks that do not reduce: the inputs' and a pattern's binders (`extendBinders? … = some …`,
or `(extendBinder? …).isSome` for one binder) and a constructor's instantiation
(`constructorInstantiationValid … = true`). A goal over a program `p` with a hypothesis
`base.Extends p` is first taken to `base.extend tail`, where checks reading `base`'s signatures
reduce.

The checks read the context at each node: the context after the inputs, then after each binder in
scope there, each `ctx.withLocal b.id b.scheme b.schemeRequirements`. Calls are not prepared: a
body that calls needs the callee's law among the extra facts, or `solcore_prepare` at closed
types. -/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Tactic
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Helpers

theorem extendBinder?_of_isSome {owner : Resolved.DeclarationId} {context : SourceSemantics.Context}
    {binder : TypedBinder} (admitted : (extendBinder? owner context binder).isSome = true) :
    extendBinder? owner context binder =
      some (context.withLocal binder.id binder.scheme binder.schemeRequirements) := by
  unfold extendBinder? at admitted ⊢
  split <;> simp_all

theorem extendBinders?_cons_of {owner : Resolved.DeclarationId}
    {context next final : SourceSemantics.Context} {binder : TypedBinder} {rest : List TypedBinder}
    (one : extendBinder? owner context binder = some next)
    (others : extendBinders? owner next rest = some final) :
    extendBinders? owner context (binder :: rest) = some final := by
  simp only [extendBinders?, one, others]

theorem extendBinders?_nil (owner : Resolved.DeclarationId) (context : SourceSemantics.Context) :
    extendBinders? owner context [] = some context := rfl

/-- `ctx` with `binders` added in order, as the evaluator's checks give it. -/
def localsContext (ctx : SourceSemantics.Context) (binders : List TypedBinder) : SourceSemantics.Context :=
  binders.foldl (fun c b => c.withLocal b.id b.scheme b.schemeRequirements) ctx

/-- The checks of `binders` added one by one from `ctx`. -/
def binderChecks (owner : Resolved.DeclarationId) :
    SourceSemantics.Context → List TypedBinder → List Bool
  | _, [] => []
  | ctx, b :: bs => (extendBinder? owner ctx b).isSome ::
      binderChecks owner (ctx.withLocal b.id b.scheme b.schemeRequirements) bs

/-- The static checks a run of `body` makes on its binders and constructors: the inputs from the
body's context, then at each site (`sites`) a `let`'s binder, each pattern's binders, and each
constructor's instantiation, at the context after the inputs and the binders in scope there. -/
def staticChecks (body : BodyInstance) : List Bool :=
  let src := body.source
  let ctx := localsContext body.context src.inputs
  binderChecks src.owner body.context src.inputs ++ (sites src).flatMap fun (tag, scope) =>
    let here := localsContext ctx scope
    match tag, src.nodes[tag.occurrenceId.index]? with
    | .statement _, some (.statement { form := .letDecl b _, .. }) => [(extendBinder? src.owner here b).isSome]
    | .statement _, some (.statement { form := .matchWith m, .. }) =>
      m.cases.flatMap fun arm => binderChecks src.owner here (CaptureBinders.patternBinders arm.pattern)
    | .expression _, some (.expression { form := .constructor ctor _, .. }) =>
      [constructorInstantiationValid here ctor]
    | _, _ => []

/-- A law's premise over type variables: every static check of `body` holds. At closed types it
is `rfl`; `solcore_trace` takes from it each check that does not reduce. -/
abbrev StaticChecks (body : BodyInstance) : Prop := (staticChecks body).all id = true

theorem check_of_all {checks : List Bool} (all : checks.all id = true) {i : Nat} {b : Bool}
    (at_ : checks[i]? = some b) : b = true := by
  simpa using List.all_eq_true.mp all b (List.mem_of_getElem? at_)

theorem extendBinders?_of_isSome {owner : Resolved.DeclarationId} :
    ∀ {context : SourceSemantics.Context} {binders : List TypedBinder},
      (extendBinders? owner context binders).isSome = true →
        extendBinders? owner context binders = some (localsContext context binders)
  | _, [], _ => rfl
  | context, b :: bs, admitted => by
    cases one : extendBinder? owner context b with
    | none => simp [extendBinders?, one] at admitted
    | some next =>
      have first := extendBinder?_of_isSome (owner := owner) (context := context) (binder := b) (by simp [one])
      rw [one] at first
      cases first
      simp only [extendBinders?, one] at admitted ⊢
      exact extendBinders?_of_isSome admitted

/-- `ctx` after one binder, with the binder's parts in constructor form. -/
private def withLocal (ctx binder : Expr) : MetaM Expr := do
  let part (n : Name) := loadedTerm (field n binder)
  mkAppM ``SourceSemantics.Context.withLocal
    #[ctx, ← part ``TypedBinder.id, ← part ``TypedBinder.scheme, ← part ``TypedBinder.schemeRequirements]

private def withLocals (ctx : Expr) (binders : Array Expr) : MetaM Expr :=
  binders.foldlM withLocal ctx

/-- The sites of the body source `src`, each as `loadedTerm` gives it. Meta's `whnf` caches no
term with free variables, so at type variables each element of `sites src` reduces again what
the ones before it did, growing fourfold with each level of nesting. The type variables stand
aside as placeholder constants while the list's spine reduces (no step looks at a type), and go
back in each site; should a step need one, the sites are read at the variables. -/
private def sitesOf (src : Expr) : MetaM (Array Expr) := do
  let data ← loadedTerm src
  let vars := (Lean.collectFVars {} data).fvarIds
  let atoms := vars.mapIdx fun i _ => mkConst (Name.mkNum `_solcore_trace_atom i)
  let back (e : Expr) : Expr := e.replace fun
    | .const (.num `_solcore_trace_atom i) _ => vars[i]?.map mkFVar
    | _ => none
  try
    let xs ← spine (mkApp (mkConst ``sites) (data.replaceFVars (vars.map mkFVar) atoms))
    xs.mapM fun x => loadedTerm (back x)
  catch _ => loadedElements (mkApp (mkConst ``sites) src)

/-- `check = true` from a hypothesis `StaticChecks B` that lists `check`. -/
private def fromStaticChecks? (check : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    unless type.isAppOf ``StaticChecks do continue
    let checks := mkApp (mkConst ``staticChecks) type.appArg!
    for (b, i) in (← spine checks).toList.zipIdx do
      if ← isDefEq b check then
        let at_ ← mkExpectedTypeHint (← mkEqRefl (← mkSome (mkConst ``Bool) b))
          (← mkEq (← mkAppM ``GetElem?.getElem? #[checks, mkNatLit i]) (← mkSome (mkConst ``Bool) b))
        let proof := mkApp5 (mkConst ``check_of_all) checks d.toExpr (mkNatLit i) b at_
        return some (← mkExpectedTypeHint proof (← mkEq check (mkConst ``Bool.true)))
  return none

/-- A proof of `stmt`: by reduction, else by a hypothesis of that statement, else (for
`check = true`) by a hypothesis `StaticChecks B`. -/
private def byReductionOrHypothesis? (stmt : Expr) : MetaM (Option Expr) := do
  let some (_, lhs, rhs) := stmt.eq? | return none
  if ← withTransparency .default (isDefEq lhs rhs) then
    return some (← mkExpectedTypeHint (← mkEqRefl rhs) stmt)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      if ← isDefEq d.type stmt then return some (← mkExpectedTypeHint d.toExpr stmt)
  if rhs.isConstOf ``Bool.true then return ← fromStaticChecks? lhs
  return none

private def checkError (stmt : Expr) : MetaM α :=
  throwError "solcore_trace: this check does not reduce at the type variables and no hypothesis \
    states it; add it as a premise (or `StaticChecks body`):{indentExpr stmt}"

private def isSomeOf (lhs : Expr) : MetaM Expr := do
  mkEq (← mkAppM ``Option.isSome #[lhs]) (mkConst ``Bool.true)

/-- `extendBinder? owner ctx b = some (ctx.withLocal …)`: by reduction, a hypothesis, or a
hypothesis that it `isSome`. -/
private def bindOne (owner ctx binder : Expr) : MetaM (Expr × Expr) := do
  let next ← withLocal ctx binder
  let lhs := mkApp3 (mkConst ``extendBinder?) owner ctx binder
  let stmt ← mkEq lhs (← mkSome (mkConst ``SourceSemantics.Context) next)
  if let some proof ← byReductionOrHypothesis? stmt then return (next, proof)
  if let some proof ← byReductionOrHypothesis? (← isSomeOf lhs) then
    return (next, ← mkExpectedTypeHint (← mkAppM ``extendBinder?_of_isSome #[proof]) stmt)
  checkError stmt

/-- `extendBinders? owner ctx binders = some ctx'`, stated with `binders` as `list` (a term that
reduces to the literal `elements`): whole, else binder by binder. -/
private def bindAll (owner ctx list : Expr) (elements : Array Expr) : MetaM (Expr × Expr) := do
  let final ← withLocals ctx elements
  let lhs := mkApp3 (mkConst ``extendBinders?) owner ctx list
  let stmt ← mkEq lhs (← mkSome (mkConst ``SourceSemantics.Context) final)
  if let some proof ← byReductionOrHypothesis? stmt then return (final, proof)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type (← isSomeOf lhs) then
      return (final, ← mkExpectedTypeHint (← mkAppM ``extendBinders?_of_isSome #[d.toExpr]) stmt)
  let mut steps := #[]
  let mut current := ctx
  for binder in elements do
    let (next, proof) ← bindOne owner current binder
    steps := steps.push proof
    current := next
  let mut proof := mkApp2 (mkConst ``extendBinders?_nil) owner current
  for step in steps.reverse do
    proof ← mkAppM ``extendBinders?_cons_of #[step, proof]
  return (final, ← mkExpectedTypeHint proof stmt)

private def check (stmt : Expr) : MetaM Expr := do
  match ← byReductionOrHypothesis? stmt with
  | some proof => return proof
  | none => checkError stmt

/-- What the run of a body needs: its rules, each fact a proof term. -/
private structure Trace where
  rules : Array (RuleOf Expr) := #[]

/-- The facts of one body `B` at the context `ctx` after its inputs. -/
private def traceBody (B ctx : Expr) : MetaM Trace := do
  let src := field ``BodyInstance.source B
  let owner := field ``TypedSource.owner src
  let nodes ← loadedElements (field ``TypedSource.nodes src)
  let mut t : Trace := {}
  let mut lookups : Std.HashMap Nat Expr := {}
  for node in nodes do
    let (expr, raw) ← match_expr node with
      | Node.expression raw => pure (true, raw)
      | Node.statement raw => pure (false, raw)
      | _ => throwError "expected a node, got {node}"
    let id ← match_expr raw with
      | ExpressionNode.mk id _ _ _ _ _ _ => pure id
      | StatementNode.mk id _ _ _ => pure id
      | _ => throwError "expected a node in constructor form, got {raw}"
    let op := if expr then ``TypedSource.lookupExpression? else ``TypedSource.lookupStatement?
    let stmt ← mkEq (mkApp2 (mkConst op) src id) (← mkSome (← inferType raw) raw)
    let fact ← mkExpectedTypeHint (← mkEqRefl (← mkSome (← inferType raw) raw)) stmt
    lookups := lookups.insert (← occurrenceIndex id) fact
    if expr then
      t := { t with rules := t.rules.push (.apply ``evalExpression_of_lookup #[fact]) }
    else
      let rules := t.rules.push (.apply ``evalStatement_of_lookup #[fact])
      t := { t with rules := rules.push (.apply ``evalFunctionStatements_last #[fact]) }
  for site in ← sitesOf src do
    let_expr Prod.mk _ _ tag scope := site | throwError "expected a site, got {site}"
    let at_ ← withLocals ctx (← loadedElements scope)
    let some node := nodes[← occurrenceIndex tag.appArg!]? | throwError "missing node {tag}"
    let form ← match_expr node.appArg! with
      | ExpressionNode.mk _ _ _ form _ _ _ => pure form
      | StatementNode.mk _ _ _ form => pure form
      | _ => throwError "expected a node in constructor form, got {node}"
    if tag.isAppOf ``NodeId.statement then
      match_expr form with
      | StatementForm.matchWith m =>
        let some scrutinee := lookups[← occurrenceIndex (← loadedTerm (field ``MatchResolution.scrutinee m))]?
          | throwError "missing scrutinee of {m}"
        t := { t with rules := t.rules.push (.matchWith m scrutinee) }
        let cases ← loadedTerm (field ``MatchResolution.cases m)
        let fallback ← loadedTerm (field ``MatchResolution.defaultBody m)
        let mut compiled := #[]
        for arm in ← loadedElements cases do
          let pattern := field ``TypedMatchCase.pattern arm
          let some code ← someLoaded? (mkApp2 (mkConst ``patternCode) at_ pattern)
            | throwError "solcore_trace: the pattern's code does not reduce:{indentExpr pattern}"
          compiled := compiled.push (← mkAppM ``Prod.mk #[code, ← loadedTerm (field ``TypedMatchCase.body arm)])
          let list ← loadedTerm (field ``CaptureBinders.patternBinders pattern)
          let (_, bind) ← bindAll owner at_ list (← loadedElements list)
          t := { t with rules := t.rules.push (.fact bind) }
        let select ← withLocalDeclD `value (mkConst ``Value) fun v => do
          let lhs := mkApp4 (mkConst ``selectCase?) at_ v cases fallback
          let rhs := mkApp4 (mkConst ``selectArms) at_ v
            (Load.listExpr (mkConst ``Arm) compiled) fallback
          let stmt ← mkForallFVars #[v] (← mkEq lhs rhs)
          mkExpectedTypeHint (← mkLambdaFVars #[v] (← mkEqRefl rhs)) stmt
        t := { t with rules := t.rules.push (.fact select) }
      | StatementForm.letDecl binder initializer =>
        let (_, bind) ← bindOne owner at_ binder
        let eq := if initializer.isAppOf ``Option.none then ``evalStatementForm_letUninitialized
          else ``evalStatementForm_letInitialized
        t := { t with rules := t.rules.push (.apply eq #[bind]) }
      | _ => pure ()
    else
      let literal (source res : Expr) : MetaM (Array (RuleOf Expr)) := do
        let test := mkApp3 (mkConst ``requirementProves) at_
          (field ``IntegerLiteralResolution.requirement res)
          (field ``ProgramSignatures.builtinIntPredicate (field ``IntegerLiteralResolution.targetType res))
        let mut rules := #[RuleOf.fact (← check (← mkEq test (mkConst ``Bool.true)))]
        let op := mkApp2 (mkConst ``integerLiteralValue?) source res
        if let some value ← integerLiteralValue source res then
          let stmt ← mkEq op (← mkSome (mkConst ``Value) value)
          rules := rules.push (.fact (← mkExpectedTypeHint (← mkEqRefl (← mkSome (mkConst ``Value) value)) stmt))
        -- A literal with a constant: its type is no builtin integer type, and the constant has it.
        -- The constant as the document spells it, so the fact's statement is the run's.
        let constant ← whnf (field ``IntegerLiteralResolution.constant res)
        if constant.isAppOfArity ``Option.some 2 then
          let target ← loadedTerm (field ``IntegerLiteralResolution.targetType res)
          rules := rules.push (.fact (← check (← mkEq (mkApp (mkConst ``integerLiteralCarrier) target)
            (mkConst ``Bool.false))))
          let typed (c : Expr) := mkEq (mkApp3 (mkConst ``constantHasType) at_ c target)
            (mkConst ``Bool.true)
          -- For every word and integer leaf, as the run spells them (`Helpers.withConstantLeaves`).
          let leaves ← withConstantLeaves constant.appArg! fun vars c => do
            let stmt ← typed c
            if ← withTransparency .default (isDefEq (mkConst ``Bool.true) stmt.appFn!.appArg!) then
              let general ← mkForallFVars vars stmt
              return some (← mkExpectedTypeHint (← mkLambdaFVars vars (← mkEqRefl (mkConst ``Bool.true)))
                general)
            return none
          rules := rules.push (.fact (← match leaves with
            | some proof => pure proof
            | none => do check (← typed constant.appArg!)))
        return rules
      match_expr form with
      | ExpressionForm.constructor inst _ =>
        t := { t with rules := t.rules.push (.fact (← check (← mkEq
          (mkApp2 (mkConst ``constructorInstantiationValid) at_ inst) (mkConst ``Bool.true)))) }
      | ExpressionForm.integerLiteral source res => t := { t with rules := t.rules ++ (← literal source res) }
      | ExpressionForm.fromIntegerLiteral source res => t := { t with rules := t.rules ++ (← literal source res) }
      | _ => pure ()
  return t

/-- If the goal's program is a variable with a hypothesis `base.Extends p`, take `p` to
`base.extend tail`: checks that read `base`'s signatures then reduce. -/
private def atExtension : TacticM Unit := withMainContext do
  let some call := (← getMainTarget).find? (·.isAppOf ``invokeBody) | return
  let_expr invokeBody p _ _ _ := call | return
  unless p.isFVar do return
  for d in ← getLCtx do
    let_expr Program.Extends base dest := d.type | continue
    unless dest == p && base.isConst do continue
    let h ← Term.exprToSyntax d.toExpr
    -- One quotation, so the hygienic `e` is the same name in both tactics.
    evalTactic (← `(tactic| (obtain ⟨_, e⟩ := Tactic.exists_tail $h; subst e)))
    return

/-- Close `CallOutcome (invokeBody p B ev args) h result state` for a body `B` over type
variables: its lookups and static checks read from `B`, the checks that do not reduce from
hypotheses of the same statement, then one `simp` run with `solcore_eval`, `solcore_law` and the
extra facts. -/
syntax "solcore_trace" (" [" Parser.Tactic.simpLemma,* "]")? : tactic

private def trace (more : Array (TSyntax ``Parser.Tactic.simpLemma)) : TacticM Unit := withMainContext do
  let some call := (← getMainTarget).find? (·.isAppOf ``invokeBody)
    | throwError "solcore_trace: expected a goal about `invokeBody p body evidence arguments`"
  let_expr invokeBody _ B ev _ := call
    | throwError "solcore_trace: expected a goal about `invokeBody p body evidence arguments`"
  let src := field ``BodyInstance.source B
  let context := field ``BodyInstance.context B
  let inputsList := field ``TypedSource.inputs src
  let inputs ← loadedElements inputsList
  let (ctx, params) ← bindAll (field ``TypedSource.owner src) context inputsList inputs
  let covers ← check (← mkEq (mkApp2 (mkConst ``evidenceCovers) context ev) (mkConst ``Bool.true))
  let rootsOp := field ``statementRoots? (field ``TypedSource.roots src)
  let some roots ← someLoaded? rootsOp | throwError "solcore_trace: the body's roots do not reduce"
  let rootsFact ← mkExpectedTypeHint (← mkEqRefl (← mkSome (← inferType roots) roots))
    (← mkEq rootsOp (← mkSome (← inferType roots) roots))
  let inputsData := Load.listExpr (mkConst ``TypedBinder) inputs
  let inputsFact ← mkExpectedTypeHint (← mkEqRefl inputsData) (← mkEq inputsList inputsData)
  let result := field ``BodyInstance.resultType B
  let resultData ← loadedTerm result
  let resultFact ← mkExpectedTypeHint (← mkEqRefl resultData) (← mkEq result resultData)
  let t ← traceBody B ctx
  let term (e : Expr) : TacticM Term := Term.exprToSyntax e
  let mut lemmas : Array (TSyntax ``Parser.Tactic.simpLemma) := #[]
  for rule in #[RuleOf.fact inputsFact, .fact resultFact] ++ t.rules do
    lemmas := lemmas.push (← rule.simpArg term)
  evalTactic (← `(tactic| apply callOutcome_of_append))
  evalTactic (← `(tactic| rw [invokeBody_of_facts $(← term covers) $(← term rootsFact) $(← term params)]))
  focus do
    evalTactic (← `(tactic| simp (disch := first | assumption | solcore_extension | decide)
      [solcore_eval, solcore_law, $lemmas,*, $more,*]))
    closeRunEquations

elab_rules : tactic
  | `(tactic| solcore_trace $[[$extra,*]]?) => do
    atExtension
    trace (extra.map (·.getElems) |>.getD #[])

end Solcore.Prove.Tactic
