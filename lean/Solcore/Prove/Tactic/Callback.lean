import Solcore.Prove.Tactic.Run

/-! A callee passed to a caller as a value (a callback): what its call does, for any incoming cells.

- `CallWitness call s post`: from state `s`, `call` ends with a result and heap satisfying `post`,
  whatever the incoming cells; `CallFrom saved …` asks only for cells that extend `saved`.
- `Returns.callback`, `Reverts.callback`: a function's `Returns`/`Reverts` as a witness;
  `CallWitness.map` weakens its postcondition.
- `OutputsBytes`, `CallWitness.outputs`, `CallWitness.reverts`: a terminal witness (RETURN, revert)
  back to the entry's shapes.
- `solcore_obtain_call w preserving prior as ⟨r, k, eqn, post⟩`: in a caller's run, find the call
  that `w` describes and obtain its result `r`, heap `k`, outcome equation `eqn` and `post`. -/

namespace Solcore.Prove
open Frontend SourceInference SourceSemantics Dynamic Eval

/-- A postcondition on the actual result and heap of an evaluated call, for any incoming cells. -/
def CallWitness (call : EvalM Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop) : Prop :=
  ∀ cells, ∃ r k, call.outcome ⟨cells,s⟩ = some (r,k) ∧ post r k

/-- Restrict the incoming cells to extensions of a caller prefix. Terminal postconditions can retain that prefix. -/
def CallFrom (saved : List Cell) (call : EvalM Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop) : Prop :=
  ∀ cells, saved <+: cells → ∃ r k, call.outcome ⟨cells,s⟩ = some (r,k) ∧ post r k

theorem CallWitness.fromPrefix {call s post} (run : CallWitness call s post) (saved : List Cell) :
    CallFrom saved call s post := fun cells _ => run cells

theorem CallFrom.all {call s post} (run : CallFrom [] call s post) : CallWitness call s post :=
  fun cells => run cells List.nil_prefix

/-- A witness for a weaker postcondition (std's `ABI/Compose` uses it). -/
theorem CallWitness.map {call s} {P Q : Except Stop Value → Heap → Prop}
    (run : CallWitness call s P) (weaken : ∀ r k, P r k → Q r k) : CallWitness call s Q := by
  intro cells
  obtain ⟨r,k,eq,h⟩ := run cells
  exact ⟨r,k,eq,weaken r k h⟩

theorem Returns.callback {p body args s v t} {fn : GlobalFunction}
    (resolve : functionInstance? p fn.instantiation = some body)
    (spec : Returns p body fn.evidence args s v t) :
    CallWitness (applyFunction p fn.instantiation fn.evidence args) s (fun r k => r = .ok v ∧ k.evm = t) := by
  rw [applyFunction_of_instance resolve]
  intro cells
  obtain ⟨k,_,state,run⟩ := spec ⟨cells,s⟩ rfl
  exact ⟨_,k,EvalM.returns_iff_outcome.mp run,rfl,state⟩

theorem Reverts.callback {p body args s bs} {fn : GlobalFunction}
    (resolve : functionInstance? p fn.instantiation = some body)
    (spec : Reverts p body fn.evidence args s bs) :
    CallWitness (applyFunction p fn.instantiation fn.evidence args) s
      (fun r _ => ∃ reason, r = .error (.fault reason) ∧ revertData? reason = some bs) := by
  rw [applyFunction_of_instance resolve]
  intro cells
  obtain ⟨reason,k,_,data,run⟩ := spec ⟨cells,s⟩ rfl
  exact ⟨_,k,EvalM.faults_iff_outcome.mp run,reason,rfl,data⟩

/-- The witnessed RETURN shape used by the terminal observation at an entry. -/
def OutputsBytes (call : EvalM Value) (s : Evm.State) (bs : Evm.Bytes) (t : Evm.State) : Prop :=
  ∀ h : Heap, h.evm = s → ∃ k, call.Faults h (.halted (.output bs)) k ∧ k.evm = t

theorem CallWitness.outputs {call s bs t} (run : CallWitness call s
    (fun r k => r = .error (.fault (.halted (.output bs))) ∧ k.evm = t)) : OutputsBytes call s bs t := by
  rintro ⟨cells,_⟩ rfl
  obtain ⟨_,k,eq,rfl,state⟩ := run cells
  exact ⟨k,EvalM.faults_iff_outcome.mpr eq,state⟩

theorem CallWitness.reverts {p body dict args s bs} (run : CallWitness (invokeBody p body dict args) s
    (fun r _ => ∃ reason, r = .error (.fault reason) ∧ revertData? reason = some bs)) :
    Reverts p body dict args s bs := by
  apply reverts_of_found_fault
  rintro ⟨cells,_⟩ rfl
  obtain ⟨_,k,eq,reason,rfl,data⟩ := run cells
  exact ⟨reason,k,eq,data⟩

namespace Tactic
open Lean Meta Elab Tactic

/-- Instantiate a callee witness at the heap supplied by the unfolded caller. -/
elab "solcore_obtain_call " witness:ident &" preserving " prior:ident " as " result:ident heap:ident eqn:ident post:ident : tactic => withMainContext do
  let proof ← getFVarId witness
  let t := (← instantiateMVars (← inferType (mkFVar proof))).consumeMData.headBeta
  let_expr CallFrom _ call state _ := t | throwErrorAt witness "expected a CallFrom witness"
  let rec visit (e : Expr) : MetaM (Option Expr) := do
    if e.isAppOfArity ``EvalM.outcome 3 && !e.hasLooseBVars then
      let xs := e.getAppArgs
      if ← isDefEq xs[1]! call then
        let h := xs[2]!
        let evm ← if h.isAppOfArity ``Heap.mk 2 then pure h.getAppArgs[1]! else mkAppM ``Heap.evm #[h]
        if ← isDefEq evm state then return some h
    match e with
    | .app f a => if let some h ← visit f then return some h else visit a
    | .lam _ a b _ | .forallE _ a b _ => if let some h ← visit a then return some h else visit b
    | .mdata _ b | .proj _ _ b => visit b
    | .letE _ _ v b _ => if let some h ← visit v then return some h else visit b
    | _ => return none
  let some h ← visit (← getMainTarget) | throwErrorAt witness "the caller has not reached the witnessed call"
  let cellExpr ← if h.isAppOfArity ``Heap.mk 2 then pure h.getAppArgs[0]! else mkAppM ``Heap.cells #[h]
  let observed := mkApp (mkFVar proof) cellExpr
  let named := mkIdent (← mkFreshUserName `observed)
  liftMetaTactic1 fun goal => do
    let asserted ← goal.assert named.getId (← inferType observed) observed
    return (← asserted.intro1P).2
  evalTactic (← `(tactic| obtain ⟨$result:ident,$heap:ident,$eqn:ident,$post:ident⟩ := $named (by first | exact $prior | exact List.prefix_append_of_prefix $prior)))

/-- `solcore_obtain_call w preserving prior as ⟨r, k, eqn, post⟩`: the four names as a pattern, the
same as `… as r k eqn post`. -/
macro "solcore_obtain_call " witness:ident &" preserving " prior:ident " as " "⟨" result:ident ", "
    heap:ident ", " eqn:ident ", " post:ident "⟩" : tactic =>
  `(tactic| solcore_obtain_call $witness preserving $prior as $result $heap $eqn $post)

end Tactic
end Solcore.Prove

