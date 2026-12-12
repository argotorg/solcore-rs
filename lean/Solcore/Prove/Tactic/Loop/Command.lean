import Solcore.Prove.Tactic.Loop.Laws
import Solcore.Prove.Tactic.Helpers
import Solcore.Prove.Tactic.Sites
import Solcore.Prove.Tactic.Prepare.Registry

/-!
# Loops: the commands

* `solcore_loop A as L` names a loop of the body prepared as `A` by what it reads from the body:
  `L.run`, `L.env`, `L.context` and `L.round`.
* `solcore_generalize_fresh` makes the callees' cells in a goal variables before a loop's law is
  used, and `solcore_frame_facts` closes the law's premises at the heap a run reached.
-/

namespace Solcore.Prove
open Frontend SourceInference SourceSemantics Dynamic Eval

namespace Tactic

/-- Close the premises a loop's law leaves at the heap a run reached: reads of the frame's cells
through the callees' cells (`get_after_cells`), and indices that differ. -/
macro "solcore_frame_facts" : tactic =>
  `(tactic| all_goals first | omega | simp [TypeSystem.Ty.word, get_after_cells, get_after_cells_zero])

open Lean Meta Elab Command

open Helpers

/-- `solcore_loop A as L` names the first `for` or `while` loop of the body prepared as `A`;
`solcore_loop A i as L` names its `i`-th, counting from 0 in source order. It defines

* `L.env l₀ … lₙ : Environment`, the loop's frame's locals at cells `l₀ … lₙ`, parameters first,
  in declaration order;
* `L.context p`, the frame's context: the body's context with those locals;
* `L.run p env`, the `evalLoop` call at that context and `env`, from the condition on (for a
  `for` loop, after its initializer);
* `L.round p env : L.run p env = loopRound … (L.run p env)`, the round equation.

The definitions are reducible, so a fact about `L.run p (L.env …)` rewrites the `evalLoop` that
`solcore_run` reaches. -/
syntax "solcore_loop " ident (ppSpace num)? " as " ident : command

elab_rules : command
  | `(solcore_loop $label:ident $[$position:num]? as $name:ident) => liftTermElabM do
    let wanted := position.map (·.getNat) |>.getD 0
    let source ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom label (label.getId ++ `source))
    let prefix_ := source.getPrefix
    unless (Tactic.prepared.getState (← getEnv)).contains prefix_ do
      throwErrorAt label "no prepared body {prefix_}"
    let ns := (← getCurrNamespace) ++ name.getId
    withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      let src ← applyProgram source p
      let nodes ← loadedElements (field ``TypedSource.nodes src)
      let sites ← loadedElements (mkApp (mkConst ``sites) src)
      -- The loops in source order: the sites list a body's statements in that order.
      -- Each loop's condition, post items and body, in source order: the sites list a body's
      -- statements in that order.
      let mut loops := #[]
      for site in sites do
        let_expr Prod.mk _ _ tag _ := site | throwError "expected a site, got {site}"
        let_expr NodeId.statement id := tag | continue
        let some node := nodes[← occurrenceIndex id]? | throwError "missing node {tag}"
        let_expr Node.statement statement := node | throwError "expected a statement node, got {node}"
        let_expr StatementNode.mk _ _ _ form := statement
          | throwError "expected a statement node in constructor form, got {statement}"
        match_expr form with
        | StatementForm.forLoop _ condition post body => loops := loops.push (condition, post, body)
        | StatementForm.whileLoop condition body =>
          loops := loops.push (condition, Load.listExpr (mkConst ``ForItemForm) #[], body)
        | _ => pure ()
      let some (condition, post, body) := loops[wanted]?
        | throwErrorAt label "{prefix_} has {loops.size} loops, so none at position {wanted}"
      -- The condition's site has the frame's locals: those in scope, then the initializer's.
      let conditionIndex ← occurrenceIndex condition
      let mut frameLocals := none
      for site in sites do
        let_expr Prod.mk _ _ tag scope := site | throwError "expected a site, got {site}"
        let_expr NodeId.expression id := tag | continue
        if (← occurrenceIndex id) == conditionIndex then frameLocals := some scope
      let some found := frameLocals | throwError "no site for the loop's condition"
      let locals ← loadedElements found
      let context ← match locals.back? with
        | some last => applyProgram (numbered prefix_ "context" (← binderIndex last)) p
        | none => applyProgram (prefix_ ++ `parameters) p
      let evidence ← applyProgram (prefix_ ++ `evidence) p
      let inputs ← loadedElements (field ``TypedSource.inputs src)
      let binders := inputs ++ locals
      let environment := mkConst ``Dynamic.Environment
      -- `L.env`: one cell index per local, the latest first in the list, as `let` prepends it.
      let names := binders.mapIdx fun i _ => (Name.mkSimple s!"l{i}", fun _ => pure (mkConst ``Nat))
      let envValue ← withLocalDeclsD names fun cells => do
        let mut entries := #[]
        for (binder, cell) in binders.zip cells do
          let id ← loadedTerm (field ``TypedBinder.id binder)
          entries := entries.push (← mkAppM ``Prod.mk #[id, mkApp (mkConst ``Location.mk) cell])
        let entryType ← mkAppM ``Prod #[mkConst ``Resolved.LocalId, mkConst ``Location]
        mkLambdaFVars cells (Load.listExpr entryType entries.reverse)
      let envType ← forallTelescope (← inferType envValue) fun cells _ =>
        mkForallFVars cells environment
      Load.addData (ns ++ `env) envType envValue
      setReducibleAttribute (ns ++ `env)
      let program := mkConst ``SourceSemantics.Program
      Load.addData (ns ++ `context) (← mkArrow program (mkConst ``SourceSemantics.Context))
        (← mkLambdaFVars #[p] context)
      setReducibleAttribute (ns ++ `context)
      withLocalDeclD `env environment fun env => do
        let frame := mkAppN (mkConst ``Frame.mk) #[p, context, evidence, src, env]
        let loop := mkAppN (mkConst ``evalLoop) #[frame, condition, post, body]
        Load.addData (ns ++ `run) (← mkForallFVars #[p, env] (← inferType loop))
          (← mkLambdaFVars #[p, env] loop)
        setReducibleAttribute (ns ++ `run)
        let run := mkApp2 (mkConst (ns ++ `run)) p env
        let statement ← mkEq run (mkAppN (mkConst ``loopRound) #[frame, condition, post, body, run])
        let proof := mkAppN (mkConst ``evalLoop_eq_loopRound) #[frame, condition, post, body]
        Load.addFact (ns ++ `round) (← mkForallFVars #[p, env] statement)
          (← mkLambdaFVars #[p, env] (← mkExpectedTypeHint proof statement))

/-- The distinct `freshCells` terms in `e`, outermost first; a term inside a collected one is not
entered (it has its own outer occurrences where the goal names it). -/
private partial def freshTerms (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOf ``freshCells && !e.hasLooseBVars then
    if acc.contains e then acc else acc.push e
  else match e with
    | .app f a => freshTerms a (freshTerms f acc)
    | .lam _ t b _ | .forallE _ t b _ => freshTerms b (freshTerms t acc)
    | .letE _ t v b _ => freshTerms b (freshTerms v (freshTerms t acc))
    | .mdata _ b | .proj _ _ b => freshTerms b acc
    | _ => acc

open Lean.Elab.Tactic in
/-- Replace each callee's cells, `freshCells call h`, in the goal by a variable. After
`solcore_run A` the heap a loop starts at holds one such term per callee, each with the whole
heap before it inside; a loop's law needs only that they are lists of cells, and `rw [law]`,
its read premises and `solcore_frame_facts` then work on variables, not on those terms. It fails
when the goal has none, or when the goal depends on what the cells are. -/
elab "solcore_generalize_fresh" : tactic => liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let found := freshTerms target #[]
  if found.isEmpty then throwError "solcore_generalize_fresh: no callee cells in the goal"
  let types ← found.mapM inferType
  let names ← found.mapM fun _ => mkFreshUserName `fresh
  let type ← withLocalDeclsD (names.zip types |>.map fun (n, t) => (n, fun _ => pure t)) fun vars => do
    let map : Std.HashMap Expr Expr := (found.zip vars).foldl (fun m (e, v) => m.insert e v) {}
    let body := target.replace fun e => if e.isAppOf ``freshCells then map[e]? else none
    mkForallFVars vars body
  unless ← isTypeCorrect type do
    throwError "solcore_generalize_fresh: the goal depends on what a callee's cells are"
  let next ← mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
  g.assign (mkAppN next found)
  let (_, g') ← next.mvarId!.introNP found.size
  return [g']

end Tactic
end Solcore.Prove
