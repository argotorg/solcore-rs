import Solcore.Prove.Tactic.Bridge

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

private structure AtProgram where
  entry : Prepared
  program : Term
  extension : Term

/-- Compose the loader's checked prefix certificates, including intermediate libraries. -/
private def extensionProof (base p : Expr) : TacticM Expr := do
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

private def atProgram (alias : Ident) (p : Expr) : TacticM AtProgram := do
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

private def atGoal (alias : Ident) : TacticM AtProgram := do
  atProgram alias (← goalProgram)

private def argument (atP : AtProgram) (n : Name) : TacticM Term := do
  let id := mkCIdent n
  if atP.entry.body.isPrefixOf n then
    let info ← getConstInfo n
    if let .forallE _ domain _ _ := info.type then
      if domain.isConstOf ``SourceSemantics.Program then
        if info.isTheorem then return ← `(($id $(atP.program) $(atP.extension)))
        return ← `(($id $(atP.program)))
  return id

private def simpRule (atP : AtProgram) (names : Array Name) :
    TacticM (TSyntax ``Parser.Tactic.simpLemma) := do
  let head ← argument atP names[0]!
  let args ← (names.extract 1 names.size).mapM (argument atP)
  if names[0]! == ``evalStatementForm_match then
    let res := args[0]!
    let found := args[1]!
    `(Parser.Tactic.simpLemma| $head:term (resolution := $res) $found)
  else if names[0]! == ``evalForm_indirectCall then
    `(Parser.Tactic.simpLemma| $head:term _ $args:term*)
  else
    `(Parser.Tactic.simpLemma| $head:term $args:term*)

private def bodyOf? (alias : Ident) : TacticM (Option Name) := do
  try
    return some (← realizeGlobalConstNoOverload (mkIdentFrom alias (alias.getId ++ `body)))
  catch _ =>
    return none

/-- A prepared body named among a run's facts runs inline: its entry equations open its calls and
its facts run its nodes. A callee that reads its own locals after a closure it was passed returns
needs this, since a law cannot know that the closure kept the callee's cells. -/
private def inlined (p : Expr) (fact : TSyntax ``Parser.Tactic.simpLemma) :
    TacticM (Option (Array (TSyntax ``Parser.Tactic.simpLemma))) := do
  let `(Parser.Tactic.simpLemma| $alias:ident) := fact | return none
  let some body ← bodyOf? alias | return none
  unless (prepared.getState (← getEnv)).contains body.getPrefix do return none
  let atB ← withMainContext (atProgram alias p)
  let token (n : Name) := argument atB (atB.entry.body ++ n)
  let mut facts ← atB.entry.rules.mapM (simpRule atB)
  if atB.entry.function then
    let inst ← token `instance_eq
    facts := facts.push (← `(Parser.Tactic.simpLemma| applyFunction_of_instance $inst))
  let covers ← token `covers
  let roots ← token `roots
  let params ← token `extendsInputs
  return facts.push (← `(Parser.Tactic.simpLemma| invokeBody_of_facts $covers $roots $params))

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
private def withExplicitRfl (cfg : TSyntax ``Parser.Tactic.optConfig) :
    TSyntax ``Parser.Tactic.optConfig :=
  let item := mkNode ``Parser.Tactic.configItem
    #[mkNode ``Parser.Tactic.negConfigItem #[mkAtom "-", mkIdent `implicitDefEqProofs]]
  ⟨cfg.raw.setArg 0 (mkNullNode (#[item] ++ cfg.raw[0].getArgs))⟩

/-- Open the requested body once and run its nodes with the registered callee laws. A prepared
body named among the facts runs inline. -/
syntax "solcore_run " Parser.Tactic.optConfig ident (" [" Parser.Tactic.simpLemma,* "]")? : tactic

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
    let token (n : Name) := argument atP (atP.entry.body ++ n)
    let covers ← token `covers
    let roots ← token `roots
    let params ← token `extendsInputs
    let facts ← atP.entry.rules.mapM (simpRule atP)
    let p ← goalProgram
    let mut more ← localLaws
    for fact in extra.map (·.getElems) |>.getD #[] do
      more := more ++ ((← inlined p fact).getD #[fact])
    if atP.entry.function then
      let inst ← token `instance_eq
      evalTactic (← `(tactic| try rw [applyFunction_of_instance $inst]))
    evalTactic (← `(tactic| rw [invokeBody_of_facts $covers $roots $params]))
    let cfg := withExplicitRfl cfg
    evalTactic (← `(tactic| simp $cfg:optConfig (disch := first | assumption | exact $(atP.extension):term | solcore_extension | decide)
      [solcore_eval, solcore_law, $facts,*, $more,*] <;> try rfl))
    if observed then evalTactic (← `(tactic| all_goals try simp [$hs:ident]))

/-- Simplify a loop round or an intermediate evaluator equation using a prepared body's facts. -/
syntax "solcore_step " ident " at " term:arg (" [" Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| solcore_step $alias:ident at $program $[[$extra,*]]?) => withMainContext do
    let p ← Term.elabTerm program (some (mkConst ``SourceSemantics.Program))
    let atP ← atProgram alias p
    let facts ← atP.entry.rules.mapM (simpRule atP)
    let more := (← localLaws) ++ (extra.map (·.getElems) |>.getD #[])
    let cfg := withExplicitRfl ⟨mkNode ``Parser.Tactic.optConfig #[mkNullNode]⟩
    evalTactic (← `(tactic| simp $cfg:optConfig (disch := first | assumption | exact $(atP.extension):term | solcore_extension | decide)
      [solcore_eval, solcore_law, $facts,*, $more,*] <;> try rfl))

/-- Project a registered outcome law to a public result without opening the body again. -/
syntax "solcore_result " ident (" [" Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| solcore_result $alias:ident $[[$extra,*]]?) => do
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

end Solcore.Prove.Tactic
