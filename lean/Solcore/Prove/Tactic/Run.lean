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

private def atGoal (alias : Ident) : TacticM AtProgram := withMainContext do
  let body ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom alias (alias.getId ++ `body))
  let some entry := (prepared.getState (← getEnv)).find? body.getPrefix
    | throwErrorAt alias "no prepared body {body.getPrefix}"
  let some call := (← getMainTarget).find? fun e =>
    [``invokeBody, ``applyFunction, ``Returns, ``Reverts].contains (e.getAppFn.constName?.getD .anonymous) &&
      e.getAppNumArgs >= 4
    | throwError "expected a body or function outcome, Returns, or Reverts"
  let p := call.getAppArgs[0]!
  let base := mkConst entry.base
  let ext ← if ← isDefEq base p then pure (mkApp (mkConst ``Program.Extends.refl) base)
    else if let some h ← findLocalDeclWithType? (mkApp2 (mkConst ``Program.Extends) base p)
      then pure (mkFVar h)
    else throwError "expected a hypothesis {base}.Extends {p}"
  return ⟨entry, ← Term.exprToSyntax p, ← Term.exprToSyntax ext⟩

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

/-- A local opcode law and its future registered theorem have identical left sides. -/
private def localLaws : TacticM (Array (TSyntax ``Parser.Tactic.simpLemma)) := withMainContext do
  let mut laws := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let isLaw ← forallTelescopeReducing d.type fun _ result =>
      pure (result.isAppOf ``CallOutcome || result.eq?.any fun (_, lhs, _) => lhs.isAppOf ``EvalM.outcome)
    if isLaw then
      let term ← Term.exprToSyntax d.toExpr
      laws := laws.push (← `(Parser.Tactic.simpLemma| $term:term))
  return laws

/-- Open the requested body once and run its nodes with the registered callee laws. -/
syntax "solcore_run " ident (" [" Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| solcore_run $alias:ident $[[$extra,*]]?) => do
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
    let more := (← localLaws) ++ (extra.map (·.getElems) |>.getD #[])
    if atP.entry.function then
      let inst ← token `instance_eq
      evalTactic (← `(tactic| try rw [applyFunction_of_instance $inst]))
    evalTactic (← `(tactic| rw [invokeBody_of_facts $covers $roots $params]))
    evalTactic (← `(tactic| simp (disch := first | assumption | exact $(atP.extension):term | decide)
      [solcore_eval, solcore_law, $facts,*, $more,*] <;> try rfl))
    if observed then evalTactic (← `(tactic| all_goals try simp [$hs:ident]))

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
    evalTactic (← `(tactic| simp (disch := first | assumption | exact $(atP.extension):term | decide)
      [solcore_law, revertData?, $hs:ident, $more,*]))

end Solcore.Prove.Tactic
