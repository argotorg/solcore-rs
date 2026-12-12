import Solcore.Prove.Tactic.Opcode

/-!
# Loops

A `for` or `while` loop runs as `evalLoop frame condition post body`: rounds of the condition,
the body and the post items at one frame, until the condition is false. `solcore_run` stops
there; this file proves the loop apart and lets the run go on past it.

* `solcore_loop A as L` names the first loop of the body prepared as `A` (`solcore_loop A 1 as L`
  the second, and so on, in source order): `L.run p env` is its `evalLoop` call at environment
  `env`, `L.env l₀ … lₙ` the environment with the frame's locals at cells `l₀ … lₙ` (parameters
  first, in declaration order), `L.context p` its frame's context, and `L.round` its round
  equation. A proof names the loop by `L` and writes no expression or local id.
* A loop's law is a `LoopOutcome` of `L.run p (L.env l₀ … lₙ)` from any cells `cells` whose
  premises are reads `cells[lᵢ]? = some c` and that the indices differ: it ends with `cells`
  written in place (`cells.set l c`) followed by `freshCells`, the cells its callees appended.
  So the law holds at whatever heap the body reaches the loop with, a nest of callee cells
  included: after `solcore_run A` (and `solcore_generalize_fresh` when callees ran before the
  loop), `rw [law]` rewrites the loop, its premises are closed by
  `solcore_frame_facts`, and `solcore_step A at p` runs the body to its end.
* `evalLoop_induction` proves such a law from an invariant `Inv k h` (`k` rounds left at the heap
  `h`): each round from `Inv (k + 1)` goes on to a heap where `Inv k` holds, and the round at
  `Inv 0` ends the loop. `loopRound` is one round with `again` in place of the rounds after it.
* `read_set` and `write_set` read and write the frame's cells inside a round, where the heap is
  `cells.set l c ++ tail`; `read_prefix` and `write_prefix` below any append of cells.

`Tactic/Test/Loop.lean` and solcore-rs `std/proofs/StdProofs/Clear.lean` prove loops this way.
-/
namespace Solcore.Prove
open Frontend SourceInference SourceSemantics Dynamic Eval

/-- One round of a loop at `frame`, with `again` in place of the rounds after it: the condition,
then the body and the post items, as `evalLoop_round` unfolds the loop once. -/
@[solcore_eval] def loopRound (frame : Frame) (condition : ExpressionId)
    (post : List ForItemForm) (body : List StatementId) (again : EvalM StatementResult) :
    EvalM StatementResult := do
  let chosen ← evalExpression frame condition
  match chosen with
  | .bool false => pure (frame.context, .fallthrough frame.environment)
  | .bool true => do
      let result ← evalStatements frame body
      match result.2 with
      | .fallthrough _ => do
          let _ ← evalForItems frame post
          again
      | .continuing _ => do
          let _ ← evalForItems frame post
          again
      | .breaking _ => pure (frame.context, .fallthrough frame.environment)
      | .returned value => pure (frame.context, .returned value)
      | .fault _ => refuse (.failed "outcome of a body")
  | _ => refuse (.failed "condition")

/-- A loop is its round followed by the loop. -/
theorem evalLoop_eq_loopRound (frame : Frame) (condition : ExpressionId)
    (post : List ForItemForm) (body : List StatementId) :
    evalLoop frame condition post body =
      loopRound frame condition post body (evalLoop frame condition post body) := by
  conv => lhs; rw [evalLoop_round]
  rfl

/-- A loop that runs `n` more rounds from a heap where `Inv n` holds falls through at its frame
with the cells `written` followed by some suffix, and the EVM state `final`.

* `round`: from a heap where `Inv (k + 1)` holds, one round goes on, whatever follows it, at a
  heap `next` where `Inv k` holds (the condition was true, the body fell through or continued,
  the post items ran).
* `exit`: from a heap where `Inv 0` holds, the round ends the loop with the cells `written`
  followed by some suffix and the state `final` (the condition was false).

The frame is the same in every round, so the loop's environment is its own throughout; a round
changes only the heap. -/
theorem evalLoop_induction {frame : Frame} {condition : ExpressionId} {post : List ForItemForm}
    {body : List StatementId} (written : List Cell) (final : Evm.State) (Inv : Nat → Heap → Prop)
    (round : ∀ k h, Inv (k + 1) h → ∀ again, ∃ next,
      (loopRound frame condition post body again).outcome h = again.outcome next ∧ Inv k next)
    (exit : ∀ h, Inv 0 h → ∀ again, ∃ suffix,
      (loopRound frame condition post body again).outcome h =
        some (.ok (frame.context, .fallthrough frame.environment), ⟨written ++ suffix, final⟩)) :
    ∀ n h, Inv n h → ∃ suffix, (evalLoop frame condition post body).outcome h =
      some (.ok (frame.context, .fallthrough frame.environment), ⟨written ++ suffix, final⟩) := by
  intro n
  induction n with
  | zero =>
    intro h start
    rw [evalLoop_eq_loopRound]
    exact exit h start _
  | succ k more =>
    intro h start
    obtain ⟨next, step, rest⟩ := round k h start (evalLoop frame condition post body)
    rw [evalLoop_eq_loopRound, step]
    exact more next rest

/-- A loop's outcome as a fact for `solcore_run`: from `h` it ends with `result` and the state
`state`, with the heap's cells as `written` (the loop writes its frame's cells in place, so there
are as many) followed by the cells its callees appended, `freshCells loop h`. With `written` a
`List.set` of `h.cells`, the run after the loop reads the frame's other cells as before. -/
abbrev LoopOutcome (loop : EvalM StatementResult) (h : Heap) (written : List Cell)
    (result : Except Stop StatementResult) (state : Evm.State) : Prop :=
  loop.outcome h = some (result, ⟨written ++ freshCells loop h, state⟩)

theorem loopOutcome_of_append {loop : EvalM StatementResult} {h : Heap} {written : List Cell}
    {result : Except Stop StatementResult} {state : Evm.State}
    (same : written.length = h.cells.length)
    (run : ∃ fresh, loop.outcome h = some (result, ⟨written ++ fresh, state⟩)) :
    LoopOutcome loop h written result state := by
  obtain ⟨fresh, ran⟩ := run
  simp only [LoopOutcome, freshCells, ran, ← same, List.drop_left]

namespace Tactic

/-- A local below `cells` reads the same after other cells are appended. -/
theorem read_prefix (cells fresh : List Cell) (s : Evm.State) (i : Nat) (below : i < cells.length) :
    readCell? ⟨cells ++ fresh, s⟩ ⟨i⟩ = cells[i]? :=
  List.getElem?_append_left below

theorem write_prefix (cells fresh : List Cell) (s : Evm.State) (i : Nat) (v : Option Value)
    (below : i < cells.length) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨i⟩ v =
      cells[i]?.map (fun prev => ⟨cells.set i {prev with value := v} ++ fresh, s⟩) := by
  simp only [writeValue?, List.getElem?_append_left below]
  cases cells[i]? <;> simp [List.set_append_left _ _ below]

/-- Inside a round the heap is the loop's cells, written in place, followed by the cells callees
appended: a frame's local reads from the written cells. -/
theorem read_set (cells tail : List Cell) (s : Evm.State) (i j : Nat) (c : Cell)
    (bound : i < cells.length) :
    readCell? ⟨cells.set j c ++ tail, s⟩ ⟨i⟩ = (cells.set j c)[i]? :=
  read_prefix _ _ _ _ (by simpa using bound)

theorem write_set (cells tail : List Cell) (s : Evm.State) (i j : Nat) (c : Cell)
    (v : Option Value) (bound : i < cells.length) :
    writeValue? ⟨cells.set j c ++ tail, s⟩ ⟨i⟩ v =
      (cells.set j c)[i]?.map (fun prev => ⟨(cells.set j c).set i {prev with value := v} ++ tail, s⟩) :=
  write_prefix _ _ _ _ _ (by simpa using bound)

/-! ### A loop that writes several locals

`written cells [(l₁, c₁), …, (lₙ, cₙ)]` is `cells` with cell `cᵢ` at each index `lᵢ` (indices
that differ). A round reads and writes its frame through `read_written` and `write_written`; a
write at `lᵢ` replaces `cᵢ` in place (`set_written`, `updateAt`), so the list keeps its order and
the next heap matches the invariant's. The `if`s that `updateAt` and `getElem?_written_cons`
leave close by the law's premises that the indices differ, passed as facts. -/

/-- `cells` with cell `c` at index `l` for each `(l, c)` of `writes`. -/
def written (cells : List Cell) : List (Nat × Cell) → List Cell
  | [] => cells
  | (l, c) :: rest => (written cells rest).set l c

/-- `writes` with the cell at index `l` replaced by `c`, in place; at the end if `l` is new. -/
def updateAt (l : Nat) (c : Cell) : List (Nat × Cell) → List (Nat × Cell)
  | [] => [(l, c)]
  | (l', c') :: rest => if l' = l then (l', c) :: rest else (l', c') :: updateAt l c rest

@[simp] theorem written_nil (cells : List Cell) : written cells [] = cells := rfl

@[simp] theorem length_written (cells : List Cell) (writes : List (Nat × Cell)) :
    (written cells writes).length = cells.length := by
  induction writes with
  | nil => rfl
  | cons w rest more => simp [written, more]

@[simp] theorem updateAt_nil (l : Nat) (c : Cell) : updateAt l c [] = [(l, c)] := rfl

@[simp] theorem updateAt_cons (l l' : Nat) (c c' : Cell) (rest : List (Nat × Cell)) :
    updateAt l c ((l', c') :: rest) = if l' = l then (l', c) :: rest else (l', c') :: updateAt l c rest :=
  rfl

theorem getElem?_written_cons (cells : List Cell) (l i : Nat) (c : Cell)
    (rest : List (Nat × Cell)) (bound : l < cells.length) :
    (written cells ((l, c) :: rest))[i]? = if l = i then some c else (written cells rest)[i]? := by
  simp only [written, List.getElem?_set, length_written, bound, if_true]

/-- `getElem?_written_cons` in the form `simp` reaches when it knows the index's bound. -/
theorem getElem_written_cons (cells : List Cell) (l i : Nat) (c : Cell)
    (rest : List (Nat × Cell)) (inside : i < (written cells ((l, c) :: rest)).length) :
    (written cells ((l, c) :: rest))[i] =
      if l = i then c else (written cells rest)[i]'(by simpa using inside) := by
  simp only [written, List.getElem_set]

theorem set_written (cells : List Cell) (writes : List (Nat × Cell)) (l : Nat) (c : Cell) :
    (written cells writes).set l c = written cells (updateAt l c writes) := by
  induction writes with
  | nil => rfl
  | cons w rest more =>
    obtain ⟨l', c'⟩ := w
    by_cases same : l' = l
    · subst same; simp [written, updateAt]
    · simp only [written, updateAt, same, if_false]
      rw [List.set_comm _ _ same, more]

/-- A frame's local inside a round, whose heap is the written cells followed by callee cells. -/
theorem read_written (cells tail : List Cell) (writes : List (Nat × Cell)) (s : Evm.State)
    (i : Nat) (bound : i < cells.length) :
    readCell? ⟨written cells writes ++ tail, s⟩ ⟨i⟩ = (written cells writes)[i]? :=
  read_prefix _ _ _ _ (by simpa using bound)

theorem write_written (cells tail : List Cell) (writes : List (Nat × Cell)) (s : Evm.State)
    (i : Nat) (v : Option Value) (bound : i < cells.length) :
    writeValue? ⟨written cells writes ++ tail, s⟩ ⟨i⟩ v =
      (written cells writes)[i]?.map (fun prev =>
        ⟨written cells (updateAt i {prev with value := v} writes) ++ tail, s⟩) := by
  rw [write_prefix _ _ _ _ _ (by simpa using bound)]
  simp only [set_written]

/-- A law's read premise gives the index's bound and the cell, the two forms `simp` meets. -/
theorem bound_of_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    l < cells.length :=
  (List.getElem?_eq_some_iff.mp found).1

theorem getElem_of_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    cells[l]'(bound_of_at found) = c :=
  (List.getElem?_eq_some_iff.mp found).2

/-- A loop's law at the cells it starts from keeps them: the counter's first value is already
there. -/
theorem set_at {cells : List Cell} {l : Nat} {c : Cell} (found : cells[l]? = some c) :
    cells.set l c = cells := by
  rw [← getElem_of_at found]
  exact List.set_getElem_self _

/-- Close the premises a loop's law leaves at the heap a run reached: reads of the frame's cells
through the callees' cells (`get_after_cells`), and indices that differ. -/
macro "solcore_frame_facts" : tactic =>
  `(tactic| all_goals first | omega | simp [TypeSystem.Ty.word, get_after_cells, get_after_cells_zero])

open Lean Meta Elab Command

/-- `name.str (label ++ toString i)`, as `solcore_prepare` names a body's contexts. -/
private def numbered (parent : Name) (label : String) (i : Nat) : Name :=
  parent.str (label ++ toString i)

/-- A prepared constant, applied to the program when it varies with it. -/
private def atProgram (n : Name) (p : Expr) : MetaM Expr := do
  let c := mkConst n
  if let .forallE _ domain _ _ ← inferType c then
    if domain.isConstOf ``SourceSemantics.Program then return mkApp c p
  return c

/-- The elements of a loaded list, each as `loadedTerm` gives it. -/
private def elementsOf (e : Expr) : MetaM (Array Expr) := do
  let mut xs := #[]
  let mut e := e
  repeat
    match_expr ← whnf e with
    | List.cons _ x rest =>
      xs := xs.push (← loadedTerm x)
      e := rest
    | List.nil _ => return xs
    | _ => throwError "expected a list of loaded data, got {e}"
  return xs

private def index (id : Expr) : MetaM Nat := do
  let some i ← getNatValue? id.appArg!.appArg! | throwError "invalid occurrence id {id}"
  return i

private def binderIndex (binder : Expr) : MetaM Nat := do
  let id ← loadedTerm (mkApp (mkConst ``TypedBinder.id) binder)
  let some i ← getNatValue? id.appArg! | throwError "invalid binder {binder}"
  return i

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
    unless (prepared.getState (← getEnv)).contains prefix_ do
      throwErrorAt label "no prepared body {prefix_}"
    let ns := (← getCurrNamespace) ++ name.getId
    withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      let src ← atProgram source p
      let nodes ← elementsOf (mkApp (mkConst ``TypedSource.nodes) src)
      let sites ← elementsOf (mkApp (mkConst ``sites) src)
      -- The loops in source order: the sites list a body's statements in that order.
      let mut loops := #[]
      for site in sites do
        let tag := site.appFn!.appArg!
        unless tag.isAppOf ``NodeId.statement do continue
        let some node := nodes[← index tag.appArg!]? | throwError "missing node {tag}"
        let form := node.appArg!.getAppArgs[3]!
        if form.isAppOf ``StatementForm.forLoop || form.isAppOf ``StatementForm.whileLoop then
          loops := loops.push form
      let some form := loops[wanted]?
        | throwErrorAt label "{prefix_} has {loops.size} loops, so none at position {wanted}"
      let args := form.getAppArgs
      let (condition, post, body) := if form.isAppOf ``StatementForm.forLoop
        then (args[1]!, args[2]!, args[3]!)
        else (args[0]!, Load.listExpr (mkConst ``ForItemForm) #[], args[1]!)
      -- The condition's site has the frame's locals: those in scope, then the initializer's.
      let conditionIndex ← index condition
      let mut frameLocals := none
      for site in sites do
        let tag := site.appFn!.appArg!
        if tag.isAppOf ``NodeId.expression then
          if (← index tag.appArg!) == conditionIndex then frameLocals := some site.appArg!
      let some found := frameLocals | throwError "no site for the loop's condition"
      let locals ← elementsOf found
      let context ← match locals.back? with
        | some last => atProgram (numbered prefix_ "context" (← binderIndex last)) p
        | none => atProgram (prefix_ ++ `parameters) p
      let evidence ← atProgram (prefix_ ++ `evidence) p
      let inputs ← elementsOf (mkApp (mkConst ``TypedSource.inputs) src)
      let binders := inputs ++ locals
      let environment := mkConst ``Dynamic.Environment
      -- `L.env`: one cell index per local, the latest first in the list, as `let` prepends it.
      let names := binders.mapIdx fun i _ => (Name.mkSimple s!"l{i}", fun _ => pure (mkConst ``Nat))
      let envValue ← withLocalDeclsD names fun cells => do
        let mut entries := #[]
        for (binder, cell) in binders.zip cells do
          let id ← loadedTerm (mkApp (mkConst ``TypedBinder.id) binder)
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
