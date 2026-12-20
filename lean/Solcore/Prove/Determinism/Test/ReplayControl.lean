import Solcore.Prove.Determinism.Test.ReplayHeap

/-! Control and binding steps transport the environments returned to the caller. -/

namespace Solcore.Prove.Determinism.Test.Prefix
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

theorem arguments (p : List Cell) (xs ys as bs es)
    (head : ∀ e, Sim p id (xs e) (ys e)) (tail : ∀ is, Sim p id (as is) (bs is)) :
    Sim p id (expressionsStep xs as es) (expressionsStep ys bs es) := by
  cases es with
  | nil => exact pure_ p id _
  | cons e es => exact bind (head e) fun _ => bind (tail es) fun _ => pure_ p id _

theorem forItem (p : List Cell) (fr : Frame) (x y) (i : ForItemForm)
    (expr : ∀ e, Sim p id (x e) (y e)) :
    Sim p (item p.length) (forItemStep fr x i) (forItemStep (frame p.length fr) y i) := by
  cases i with
  | letDecl b e =>
    cases e with
    | none => exact bind (require_ p _ _) fun _ => bind (allocate_ p _ _) fun _ => pure_ p _ _
    | some e =>
      exact bind (require_ p _ _) fun _ => bind (expr e) fun _ =>
        bind (allocate_ p _ _) fun _ => pure_ p _ _
  | expression e => exact bind (expr e) fun _ => pure_ p _ _
  | assignValue a op e =>
    exact bind (test_ p _ _) fun _ => bind (resolve p fr _) fun target =>
      bind (expr e) fun v => bind (writeLocal_ p _ _ _) fun _ => pure_ p _ _
  | assignBitNot => exact refuse_ p _ _

theorem forItems (p : List Cell) (fr : Frame) (x y) (is : List ForItemForm)
    (expr : ∀ f e, Sim p id (x f e) (y (frame p.length f) e)) :
    Sim p (item p.length) (forItemsStep x fr is) (forItemsStep y (frame p.length fr) is) := by
  induction is generalizing fr with
  | nil => exact pure_ p _ _
  | cons i is ih =>
    exact bind (forItem p fr _ _ i (expr fr)) fun res =>
      ih ⟨fr.program,res.1,fr.evidence,fr.source,res.2⟩

private theorem restore (n : Nat) (e : Environment) (c : ControlOutcome) :
    control n (restoreControl e c) = restoreControl (env n e) (control n c) := by cases c <;> rfl

private theorem leave_eq (n : Nat) (fr : Frame) (x : Eval.StatementResult) :
    stmt n (leave fr x) = leave (frame n fr) (stmt n x) := by
  unfold leave stmt; rw [restore]; rfl

theorem leavePure (p : List Cell) (fr : Frame) (r : Eval.StatementResult) :
    Sim p (stmt p.length) (pure (leave fr r)) (pure (leave (frame p.length fr) (stmt p.length r))) := by
  rw [← leave_eq]; exact pure_ p _ _

theorem loop (p : List Cell) (fr : Frame) (x y a b i j again again' e ps bs)
    (expr : ∀ e, Sim p id (x e) (y e)) (blocks : ∀ is, Sim p (stmt p.length) (a is) (b is))
    (items : ∀ is, Sim p (item p.length) (i is) (j is)) (next : Sim p (stmt p.length) again again') :
    Sim p (stmt p.length) (loopStep fr x a i again e ps bs) (loopStep (frame p.length fr) y b j again' e ps bs) := by
  unfold loopStep
  apply bind (expr e); intro v
  cases v <;> try exact refuse_ p _ _
  rename_i v
  cases v
  · exact pure_ p _ _
  · apply bind (blocks bs); rintro ⟨ctx, o⟩
    cases o <;> first | exact pure_ p _ _ | exact refuse_ p _ _ | exact bind (items ps) (fun _ => next)

theorem block (p : List Cell) (fr : Frame) (s t a b ids)
    (first : ∀ i, Sim p (stmt p.length) (s i) (t i))
    (rest : ∀ f is, Sim p (stmt p.length) (a f is) (b (frame p.length f) is)) :
    Sim p (stmt p.length) (statementsStep fr s a ids) (statementsStep (frame p.length fr) t b ids) := by
  cases ids with
  | nil => exact pure_ p _ _
  | cons i ids =>
    apply bind (first i); rintro ⟨ctx,o⟩
    cases o <;> first | exact pure_ p _ _ | exact rest ⟨fr.program,ctx,fr.evidence,fr.source,_⟩ ids

theorem fnBlock (p : List Cell) (fr : Frame) (x y s t a b ids)
    (expr : ∀ e, Sim p id (x e) (y e)) (first : ∀ i, Sim p (stmt p.length) (s i) (t i))
    (rest : ∀ f is, Sim p (stmt p.length) (a f is) (b (frame p.length f) is)) :
    Sim p (stmt p.length) (functionStatementsStep fr x s a ids)
      (functionStatementsStep (frame p.length fr) y t b ids) := by
  cases ids with
  | nil => exact pure_ p _ _
  | cons i is =>
    cases is with
    | nil =>
      apply bind (require_ p _ _); intro node
      dsimp only [id]
      split <;> first | exact bind (expr _) (fun _ => pure_ p _ _) | exact first i
    | cons j js =>
      apply bind (first i); rintro ⟨ctx,o⟩
      cases o <;> first | exact pure_ p _ _ | exact rest ⟨fr.program,ctx,fr.evidence,fr.source,_⟩ (j::js)

theorem body_ (p : List Cell) (f g prog b d vs)
    (run : ∀ fr ids, Sim p (stmt p.length) (f fr ids) (g (frame p.length fr) ids)) :
    Sim p id (bodyStep f prog b d vs) (bodyStep g prog b d vs) := by
  unfold bodyStep
  apply bind (test_ p _ _); intro _
  apply bind (require_ p _ _); intro roots
  apply bind (require_ p _ _); intro ctx
  apply bind (binders p [] _ _); intro env
  apply bind (run ⟨prog,ctx,d,b.source,env⟩ roots); rintro ⟨_,o⟩
  cases o <;> first | exact pure_ p id _ | exact refuse_ p id _ | exact bind (test_ p _ _) (fun _ => pure_ p id _)

end Solcore.Prove.Determinism.Test.Prefix
