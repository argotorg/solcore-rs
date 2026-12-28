import Solcore.Prove.Tactic.Prepare

/-!
# Running a prepared body

A body prepared as `A` (`solcore_prepare`) is run by four tactics, which divide the work so:

* `solcore_run A [facts]` proves a law of the whole body: a goal `CallOutcome (invokeBody p A.body
  …) h result state` (or of `applyFunction` at `A`'s instantiation), or a `Returns`/`Reverts` of
  it. It opens the body once by its entry facts (`invokeBody_of_facts`) and runs its nodes with
  `A`'s rules, the registered `solcore_eval` equations and `solcore_law` laws, the callee laws in
  the local context and `facts`. A prepared body named among `facts` runs inline.
* `solcore_step A in p [facts]` runs part of a body without opening it: a loop's round, or what
  is left after `rw` by a loop's law. It uses `A`'s rules at the program `p` and the same sets.
* `solcore_project A [facts]` proves `Returns`/`Reverts` of a body from its registered outcome
  law, without running it again.
* `solcore_extension` closes `base.Extends p` from a hypothesis or the loaded libraries' chain;
  the three tactics above use it to discharge the rules' extension premises.
-/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Tactic
open Eval SourceSemantics

attribute [solcore_eval] selectArms matchCode matchValues matchHead skipPatterns unpackValues
  instantiationsAgree revertData?

-- A continuation runs only after its input has a value and a heap. The outcome
-- equations will open these actions at that point.
dsimproc ↓ [solcore_eval] waitBind (@Bind.bind EvalM _ _ _ _ _) := fun e => return .done e
dsimproc ↓ [solcore_eval] waitMap (@Functor.map EvalM _ _ _ _ _) := fun e => return .done e
dsimproc ↓ [solcore_eval] privateCells (@freshCells _ _ _) := fun e => return .done e

/-- A prepared body at a program: its entry, the program and the proof that it extends the base
the body was prepared at, as terms for the `simp` arguments. -/
structure PreparedAt where
  entry : Prepared
  program : Term
  extension : Term

/-- Compose the loader's checked prefix certificates, including intermediate libraries. -/
def extensionProof (base p : Expr) : MetaM Expr := do
  if ← isDefEq base p then return mkApp (mkConst ``Program.Extends.refl) p
  if let some d ← findLocalDeclWithType? (mkApp2 (mkConst ``Program.Extends) base p) then return mkFVar d
  let libs := Load.libraries.getState (← getEnv)
  let some ancestor := libs.find? (·.program == base.constName?.getD .anonymous)
    | throwError "expected a hypothesis {base}.Extends {p}"
  -- At a closed program the identity certificate starts the same walk as a local extension.
  let mut candidates := #[(p, mkApp (mkConst ``Program.Extends.refl) p)]
  for d in ← getLCtx do
    let_expr Program.Extends prefixProgram dest := d.type | continue
    if ← isDefEq dest p then candidates := candidates.push (prefixProgram, d.toExpr)
  for (prefixProgram, evidence) in candidates do
    let some lib := libs.find? (·.program == prefixProgram.constName?.getD .anonymous) | continue
    let chain := lib.under.push lib.namespaceName
    let some i := chain.idxOf? ancestor.namespaceName | continue
    let mut proof := evidence
    for ns in (chain.extract (i + 1) chain.size).reverse do
      proof ← mkAppM ``Program.Extends.trans #[mkConst (ns ++ `extends), proof]
    return proof
  throwError "expected a hypothesis extending {base} to {p}"

/-- Close a prefix premise using the parent chain of the loaded program in scope. -/
elab "solcore_extension" : tactic => withMainContext do
  let_expr Program.Extends base p := ← getMainTarget | throwError "expected a program extension"
  closeMainGoalUsing `solcore_extension fun _ _ => extensionProof base p

def preparedAt (alias : Ident) (p : Expr) : TacticM PreparedAt := do
  let body ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom alias (alias.getId ++ `body))
  let some entry := (prepared.getState (← getEnv)).find? body.getPrefix
    | throwErrorAt alias "no prepared body {body.getPrefix}"
  let base := mkConst entry.base
  let ext ← extensionProof base p
  return ⟨entry, ← Term.exprToSyntax p, ← Term.exprToSyntax ext⟩

private def goalProgram : TacticM Expr := withMainContext do
  let some call := (← getMainTarget).find? fun e =>
    [``invokeBody, ``applyFunction, ``Returns, ``Reverts].contains (e.getAppFn.constName?.getD .anonymous) &&
      e.getAppNumArgs >= 4
    | throwError "expected a body or function outcome, Returns, or Reverts"
  return call.getAppArgs[0]!

private def atGoal (alias : Ident) : TacticM PreparedAt := do
  preparedAt alias (← goalProgram)

/-- A generated constant of the body as a `simp` argument: applied to the program, and for a
fact also to the extension proof, when it takes them. -/
def argument (atP : PreparedAt) (n : Name) : TacticM Term := do
  let id := mkCIdent n
  if atP.entry.body.isPrefixOf n then
    let info ← getConstInfo n
    if let .forallE _ domain _ _ := info.type then
      if domain.isConstOf ``SourceSemantics.Program then
        if info.isTheorem then return ← `(($id $(atP.program) $(atP.extension)))
        return ← `(($id $(atP.program)))
  return id

/-- A rule as a `simp` argument, each fact as the term `arg` gives it. -/
def RuleOf.simpArg {α : Type} (arg : α → TacticM Term) :
    RuleOf α → TacticM (TSyntax ``Parser.Tactic.simpLemma)
  | .fact f => do `(Parser.Tactic.simpLemma| $(← arg f):term)
  | .apply lemma facts => do
    let args ← facts.mapM arg
    `(Parser.Tactic.simpLemma| $(mkCIdent lemma):ident $args:term*)
  | .matchWith resolution scrutinee => do
    `(Parser.Tactic.simpLemma| evalStatementForm_match (resolution := $(← arg resolution))
      $(← arg scrutinee))
  | .indirectCall noCoercions arity => do
    `(Parser.Tactic.simpLemma| evalForm_indirectCall _ $(← arg noCoercions) $(← arg arity))

/-- A prepared body's rule as a `simp` argument. -/
def simpRule (atP : PreparedAt) : Rule → TacticM (TSyntax ``Parser.Tactic.simpLemma) :=
  RuleOf.simpArg (argument atP)

/-- The body's rules and its entry: `invokeBody_of_facts` with its `covers`, `roots` and
`extendsInputs` facts, and for a function `applyFunction_of_instance` with its `instance_eq`. -/
private structure Entry where
  rules : Array (TSyntax ``Parser.Tactic.simpLemma)
  invoke : Term
  inst : Option Term

private def entryOf (atP : PreparedAt) : TacticM Entry := do
  let token (n : Name) := argument atP (atP.entry.body ++ n)
  let rules ← atP.entry.rules.mapM (simpRule atP)
  let invoke ← `(invokeBody_of_facts $(← token `covers) $(← token `roots) $(← token `extendsInputs))
  let inst ← if atP.entry.function then some <$> token `instance_eq else pure none
  return ⟨rules, invoke, inst⟩

private def bodyOf? (alias : Ident) : TacticM (Option Name) := do
  try
    return some (← realizeGlobalConstNoOverload (mkIdentFrom alias (alias.getId ++ `body)))
  catch _ =>
    return none

/-- A prepared body named among a run's facts runs inline: its entry equations open its calls and
its facts run its nodes. A callee that reads its own locals after a closure it was passed returns
needs this, since a law cannot know that the closure kept the callee's cells. -/
def inlined (p : Expr) (fact : TSyntax ``Parser.Tactic.simpLemma) :
    TacticM (Option (Array (TSyntax ``Parser.Tactic.simpLemma))) := do
  let `(Parser.Tactic.simpLemma| $alias:ident) := fact | return none
  let some body ← bodyOf? alias | return none
  unless (prepared.getState (← getEnv)).contains body.getPrefix do return none
  let e ← entryOf (← withMainContext (preparedAt alias p))
  let mut facts := e.rules
  if let some inst := e.inst then
    facts := facts.push (← `(Parser.Tactic.simpLemma| applyFunction_of_instance $inst))
  return facts.push (← `(Parser.Tactic.simpLemma| $(e.invoke):term))

/-- Use local callee laws and known allocator transitions when running a body. -/
private def localLaws : TacticM (Array (TSyntax ``Parser.Tactic.simpLemma)) := withMainContext do
  let mut laws := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    if let some (_, lhs, rhs) := d.type.eq? then
      if lhs.isAppOf ``Evm.StringMemory.allocWord && rhs.isAppOf ``Evm.Result.next &&
          rhs.getAppArgs[0]!.isAppOf ``Option.some then
        let step ← Term.exprToSyntax d.toExpr
        laws := laws.push (← `(Parser.Tactic.simpLemma| ↓stringAlloc_of_step $step:term))
    let isLaw ← forallTelescopeReducing d.type fun _ result =>
      pure (result.isAppOf ``CallOutcome || result.eq?.any fun (_, lhs, _) => lhs.isAppOf ``EvalM.outcome)
    if isLaw then
      let term ← Term.exprToSyntax d.toExpr
      laws := laws.push (← `(Parser.Tactic.simpLemma| $term:term))
  return laws

/-- `cfg` with `-implicitDefEqProofs` first, so that a rewrite by an `rfl` law keeps the law as
its proof. Without it the kernel checks each such step by unfolding both sides, and a run's states
through storage writes at hashed slots took it minutes. -/
def withExplicitRfl (cfg : TSyntax ``Parser.Tactic.optConfig) :
    TSyntax ``Parser.Tactic.optConfig :=
  let item := mkNode ``Parser.Tactic.configItem
    #[mkNode ``Parser.Tactic.negConfigItem #[mkAtom "-", mkIdent `implicitDefEqProofs]]
  ⟨cfg.raw.setArg 0 (mkNullNode (#[item] ++ cfg.raw[0].getArgs))⟩

def noConfig : TSyntax ``Parser.Tactic.optConfig := ⟨mkNode ``Parser.Tactic.optConfig #[mkNullNode]⟩

/-- The type constants that `solcore_eval` unfolds, so that a body's run spells its types in
constructor form (`Tactic/Equations`). -/
private def spelledTypes : Array Name :=
  #[``TypeSystem.Ty.word, ``TypeSystem.Ty.bool, ``TypeSystem.Ty.integer, ``TypeSystem.Ty.unit,
    ``TypeSystem.Ty.fixed, ``TypeSystem.Ty.string, ``TypeSystem.Ty.nominal, ``TypeSystem.Ty.applyMany]

/-- `type` with the type constants unfolded as a run spells them, or `none` if it names none. -/
private def respelled? (type : Expr) : MetaM (Option Expr) := do
  unless (type.find? fun e => e.isConst && spelledTypes.contains e.constName!).isSome do return none
  let mut thms : SimpTheorems := {}
  for n in spelledTypes do thms ← thms.addDeclToUnfold n
  thms ← thms.addConst ``List.foldl_cons
  thms ← thms.addConst ``List.foldl_nil
  let (type', _) ← dsimp type (← Simp.mkContext (simpTheorems := #[thms]))
  return if type' == type then none else some type'

/-- A law stated with `Ty.nominal`, `Ty.applyMany` or a builtin type's name, restated in the
spelling of a run, so that it matches a body's call. -/
private def addRespelled (thms : SimpTheorems) (origin : Origin) (levelParams : Array Name)
    (proof : Expr) (post : Bool) (inv : Bool := false) : MetaM SimpTheorems := do
  let some type ← respelled? (← inferType proof) | return thms
  thms.add origin levelParams (← mkExpectedTypeHint proof type) (inv := inv) (post := post)

/-- `simp` reduces a fact's statement, and each part it reaches under `∀` and `∧`, before it reads
the part's form. A part that is an equation, a negation, a conjunction or a `∀` only once a
reducible definition unfolds gives rules about the unfolded form, and the part as written stays
undecided in a goal. For each such part `P` this adds the rule `P = True`. -/
def addFoldedFact (thms : SimpTheorems) (origin : Origin) (levelParams : Array Name)
    (proof : Expr) (post : Bool) (config : Meta.ConfigWithKey) : MetaM SimpTheorems := do
  let mut thms := thms
  for rule in ← parts 64 proof (← inferType proof) do
    thms ← thms.add origin levelParams rule (post := post) (config := config)
  return thms
where
  /-- The proofs of `P = True`, each under the binders above its `P`, for the parts within the
  given depth of `∀` and `∧`. -/
  parts : Nat → Expr → Expr → MetaM (Array Expr)
    | 0, _, _ => return #[]
    | depth + 1, proof, type => do
      let type := (← instantiateMVars type).consumeMData
      let unfolded ← whnfR type
      let taken := unfolded.isForall || unfolded.eqOrIff?.isSome || unfolded.not?.isSome ||
        unfolded.and?.isSome
      -- `≠` unfolds too, and `simp`'s rule for it speaks of the equation as written.
      let here := if unfolded != type && taken && type.ne?.isNone then
        #[mkApp2 (mkConst ``eq_true) type proof] else #[]
      if unfolded.isForall then
        forallTelescope unfolded fun xs body => do
          return here ++ (← (← parts depth (proof.beta xs) body).mapM (mkLambdaFVars xs ·))
      else if let some (left, right) := unfolded.and? then
        return here ++ (← parts depth (.proj ``And 0 proof) left) ++
          (← parts depth (.proj ``And 1 proof) right)
      else
        return here

/-- The `simp` context of `stx` with the `solcore_law` laws and the theorems of the arguments
`facts` restated by `addRespelled`, and with the folded rules of those arguments
(`addFoldedFact`). -/
def respelledContext (stx : Syntax) (facts : Array Syntax) : TacticM MkSimpContextResult := do
  let r ← mkSimpContext stx (eraseLocal := false)
  let mut extra : SimpTheorems := {}
  if let some ext ← getSimpExtension? `solcore_law then
    for origin in (← ext.getTheorems).lemmaNames.toList do
      let .decl n post inv := origin | continue
      let (levels, proof) ← declProof n
      extra ← addRespelled extra origin levels proof post inv
  for (arg, result) in r.simpArgs do
    unless facts.contains arg do continue
    let thms := result.simpTheorems
    let some first := thms[0]? | continue
    -- A fact used in reverse (`←`) gets no folded rule.
    if arg[1].isNone then
      -- Unless the fact is marked `↑`, the folded rule runs before the fact can rewrite its
      -- arguments.
      let post := arg[0][0].getKind == ``Parser.Tactic.simpPost
      if let .decl n .. := first.origin then
        let (levels, proof) ← declProof n
        extra ← addFoldedFact extra first.origin levels proof post r.ctx.indexConfig
      else if let some h ← Term.isLocalIdent? (Parser.Term.dropParens arg[2]) then
        extra ← addFoldedFact extra first.origin #[] h post r.ctx.indexConfig
      else
        for thm in thms do
          extra ← addFoldedFact extra thm.origin thm.levelParams thm.proof post r.ctx.indexConfig
    for thm in thms do
      -- A global theorem's proof is its constant with no universe levels.
      if let .const n [] := thm.proof then
        let (levels, proof) ← declProof n
        extra ← addRespelled extra thm.origin levels proof thm.post
      else
        extra ← addRespelled extra thm.origin thm.levelParams thm.proof thm.post
  return { r with ctx := r.ctx.setSimpTheorems (r.ctx.simpTheorems.push extra) }
where
  declProof (n : Name) : CoreM (Array Name × Expr) := do
    let info ← getConstInfo n
    return (info.levelParams.toArray, mkConst n (info.levelParams.map mkLevelParam))

/-- Discharge a law's premise about a callee run on a heap that is open in its cells,
`∀ cells, CallOutcome call ⟨cells, σ⟩ (.ok v) σ'`, whose value `v` and state `σ'` the law's
conclusion leaves to it. It runs the call's outcome on a fresh `cells` with the registered sets and
`facts`, and takes `v` and `σ'` from the result. The run reduces `{ cells := cells, evm := σ }.evm`
to `σ`, so the value no longer names `cells` and can be assigned outside the binder; elaborating the
callee's law against the premise cannot, since unification does not reduce that projection. -/
syntax "solcore_premise " "[" Parser.Tactic.simpLemma,* "]" : tactic

elab_rules : tactic
  | `(tactic| solcore_premise [$facts,*]) => withMainContext do
    let goal ← getMainGoal
    let .forallE _ domain _ _ ← whnfR (← goal.getType) | throwError "expected a premise over cells"
    unless (← isDefEq domain (← mkAppM ``List #[mkConst ``Dynamic.Cell])) do
      throwError "expected a premise over cells"
    let (_, goal) ← goal.intro1
    replaceMainGoal [goal]
    goal.withContext do
      let some (_, lhs, rhs) := (← whnfR (← goal.getType)).eq? | throwError "expected a call outcome"
      unless lhs.isAppOf ``EvalM.outcome do throwError "expected a call outcome"
      let disch ← `(Parser.Tactic.tacticSeq|
        first | assumption | solcore_extension | decide | solcore_premise [$facts,*])
      let stx ← `(tactic| simp $(withExplicitRfl noConfig):optConfig (disch := $disch)
        [solcore_eval, solcore_law, $facts,*])
      let { ctx, simprocs, dischargeWrapper, .. } ← respelledContext stx (facts.getElems.map (·.raw))
      let (result, _) ← dischargeWrapper.with fun discharge? => simp lhs ctx simprocs discharge?
      unless (← withTransparency .default <| isDefEq result.expr rhs) do
        throwError "the callee's run does not give its outcome{indentExpr result.expr}{indentExpr rhs}"
      goal.assign (← mkExpectedTypeHint (← result.getProof) (← instantiateMVars (← goal.getType)))
      replaceMainGoal []

/-- Close by reflexivity the equations a run leaves, as `rfl` does on an equation: by `Eq.refl`,
which may assign a goal that the equation names (a `?_` of an earlier `refine`), then by
`Lean.MVarId.applyRfl`. Goals of other shapes are left: on `R a b` of any relation `rfl` compares
`a` with `b` before it looks at `R`, for instance `A` with `B` in `A ∧ B`. An equation is left
open too if comparing its sides reaches the recursion limit. -/
def closeRunEquations : TacticM Unit := do
  for goal in ← getGoals do
    if ← goal.isAssigned then continue
    let checkpoint ← saveState
    tryCatchRuntimeEx
      (goal.withContext do
        unless (← whnfR (← instantiateMVars (← goal.getType))).isEq do return
        try withAssignableSyntheticOpaque goal.refl
        catch _ => goal.applyRfl)
      fun e => do
        if e.isInterrupt || (e.isRuntime && !e.isMaxRecDepth) then throw e
        checkpoint.restore
  pruneSolvedGoals

/-- The run's one `simp` call: the registered equations and laws, the body's rules and `more`,
the rules' side conditions discharged by a hypothesis, the extension proof, the loaded chain,
`decide`, or a run of the callee a premise names (`solcore_premise`, with `more`). The laws and
`more` are also taken in the run's spelling of types (`respelledContext`). -/
private def runSimp (cfg : TSyntax ``Parser.Tactic.optConfig) (extension : Term)
    (facts more : Array (TSyntax ``Parser.Tactic.simpLemma)) : TacticM Unit := focus do
  let cfg := withExplicitRfl cfg
  let disch ← `(Parser.Tactic.tacticSeq|
    first | assumption | exact $extension:term | solcore_extension | decide | solcore_premise [$more,*])
  let stx ← `(tactic| simp $cfg:optConfig (disch := $disch) [solcore_eval, solcore_law, $facts,*, $more,*])
  withMainContext do
    let { ctx, simprocs, dischargeWrapper, .. } ← respelledContext stx (more.map (·.raw))
    _ ← dischargeWrapper.with fun discharge? =>
      simpLocation ctx simprocs discharge? (.targets #[] true)
  closeRunEquations

/-- Open the requested body once and run its nodes with the registered callee laws. A prepared
body named among the facts runs inline. -/
syntax (name := solcoreRun) "solcore_run " Parser.Tactic.optConfig ident (" [" Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| solcore_run $cfg:optConfig $alias:ident $[[$extra,*]]?) => do
    let atP ← atGoal alias
    let target := (← getMainTarget).consumeMData
    let observed := target.isAppOf ``Returns || target.isAppOf ``Reverts
    let hs := mkIdent (← mkFreshUserName `atState)
    if target.isAppOf ``CallOutcome then
      evalTactic (← `(tactic| apply callOutcome_of_append))
    if observed then
      let lemma := mkCIdent (if target.isAppOf ``Returns then ``returns_of_outcome else ``reverts_of_found_fault)
      evalTactic (← `(tactic| apply $lemma; intro _ $hs:ident))
    let e ← entryOf atP
    let p ← goalProgram
    let mut more ← localLaws
    for fact in extra.map (·.getElems) |>.getD #[] do
      more := more ++ ((← inlined p fact).getD #[fact])
    if let some inst := e.inst then
      evalTactic (← `(tactic| try rw [applyFunction_of_instance $inst]))
    try evalTactic (← `(tactic| rw [$(e.invoke):term]))
    catch ex =>
      let target ← instantiateMVars (← getMainTarget)
      if (target.find? (·.isConstOf (atP.entry.body ++ `body))).isSome then throw ex
      unless ((← ex.toMessageData.toString).splitOn "Did not find an occurrence").length > 1 do throw ex
      let first := match (target.find? (·.isAppOfArity ``EvalM.outcome 3)).map (·.appFn!.appArg!) with
        | some call => m!"; the first `EvalM.outcome` in the goal is of{indentExpr call}"
        | none => m!"; the goal holds no `EvalM.outcome`"
      throwError "solcore_run {alias}: the rewrite by the equation of the body prepared as {alias} found no call of it, at its prepared type arguments and evidence, in the goal{first}"
    runSimp cfg atP.extension e.rules more
    if observed then evalTactic (← `(tactic| all_goals try simp [$hs:ident]))

/-- Run part of the body prepared as `A` at the program `p` (a loop's round, or the rest after a
loop's law) with its rules, without opening the body. -/
syntax (name := solcoreStep) "solcore_step " ident " in " term:arg (" [" Parser.Tactic.simpLemma,* "]")? : tactic

private def step (alias : Ident) (program : Term)
    (extra : Option (Syntax.TSepArray ``Parser.Tactic.simpLemma ",")) : TacticM Unit := withMainContext do
  let p ← Term.elabTerm program (some (mkConst ``SourceSemantics.Program))
  let atP ← preparedAt alias p
  let facts ← atP.entry.rules.mapM (simpRule atP)
  let more := (← localLaws) ++ (extra.map (·.getElems) |>.getD #[])
  runSimp noConfig atP.extension facts more

elab_rules : tactic
  | `(tactic| solcore_step $alias:ident in $program $[[$extra,*]]?) => step alias program extra

/-- Prove `Returns` or `Reverts` of the body prepared as `A` from its registered outcome law
(`solcore_law`), without running the body again. -/
syntax "solcore_project " ident (" [" Parser.Tactic.simpLemma,* "]")? : tactic

private def project (alias : Ident) (extra : Option (Syntax.TSepArray ``Parser.Tactic.simpLemma ",")) :
    TacticM Unit := do
  let atP ← atGoal alias
  let hs := mkIdent (← mkFreshUserName `atState)
  let target := (← getMainTarget).consumeMData
  let lemma := mkCIdent (if target.isAppOf ``Reverts then ``reverts_of_found_fault else ``returns_of_outcome)
  evalTactic (← `(tactic| apply $lemma; intro _ $hs:ident))
  if atP.entry.function then
    let inst ← argument atP (atP.entry.body ++ `instance_eq)
    evalTactic (← `(tactic| rw [← applyFunction_of_instance $inst]))
  let more := (← localLaws) ++ (extra.map (·.getElems) |>.getD #[])
  evalTactic (← `(tactic|
    simp (disch := first
      | assumption
      | (rw [$hs:ident] <;> assumption)
      | exact $(atP.extension):term
      | solcore_extension
      | decide) [solcore_law, revertData?, $hs:ident, $more,*]))

elab_rules : tactic
  | `(tactic| solcore_project $alias:ident $[[$extra,*]]?) => project alias extra

end Solcore.Prove.Tactic
