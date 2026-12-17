import Solcore.Prove.Determinism.Test.ReplayHeap

/-! Expression steps commute with the caller's private cell prefix. -/

namespace Solcore.Prove.Determinism.Test.Prefix
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

def addString (p : List Cell) : Dynamic.StringPrim.Result → Dynamic.StringPrim.Result
  | .value v k => .value v (heap p k)
  | .fault r k => .fault r (heap p k)

private theorem stringRun (p : List Cell) (h : Heap) (op : StringPrim) (vs : List Value) :
    Dynamic.StringPrim.run? op vs (heap p h) = (Dynamic.StringPrim.run? op vs h).map (addString p) := by
  cases op <;> simp only [Dynamic.StringPrim.run?] <;> split <;> try rfl
  · rename_i bs
    simp only [show (heap p h).evm = h.evm from rfl]
    cases eq : Evm.StringMemory.allocWord bs h.evm with
    | next val s => cases val <;> rfl
    | halt r s => rfl
    | refused => rfl
  · rename_i bs
    simp only [show (heap p h).evm = h.evm from rfl]
    cases eq : Evm.StringMemory.revertBytes? bs h.evm with
    | none => rfl
    | some data => cases data <;> rfl

theorem strings (p : List Cell) (op : StringPrim) (vs : List Value) :
    Sim p id (applyStringPrim op vs) (applyStringPrim op vs) := by
  unfold applyStringPrim
  apply bind (get_ p); intro h
  rw [stringRun]
  cases Dynamic.StringPrim.run? op vs h with
  | none => exact refuse_ p id _
  | some res =>
    cases res with
    | value v k => exact bind (set_ p k) (fun _ => pure_ p id v)
    | fault r k => exact bind (set_ p k) (fun _ => fault_ p id r)

theorem binary (p : List Cell) (ty op x y) : Sim p id (applyBinary ty op x y) (applyBinary ty op x y) := by
  unfold applyBinary
  split
  · exact pure_ p id _
  · split <;> first | exact fault_ p id _ | exact refuse_ p id _

theorem builtin (p : List Cell) (fn vs) : Sim p id (applyBuiltin fn vs) (applyBuiltin fn vs) := by
  unfold applyBuiltin
  split
  · exact pure_ p id _
  · split <;> first | exact fault_ p id _ | exact refuse_ p id _

theorem coercions (p : List Cell) (path v) : Sim p id (evalCoercions path v) (evalCoercions path v) := by
  cases path <;> first | exact pure_ p id _ | exact refuse_ p id _

theorem integer (p : List Cell) (fr own lit resolution) :
    Sim p id (evalIntegerLiteral fr own lit resolution) (evalIntegerLiteral (frame p.length fr) own lit resolution) := by
  exact bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ => require_ p _ _

theorem reference (p : List Cell) (fr own resolution) :
    Sim p id (evalReference fr own resolution) (evalReference (frame p.length fr) own resolution) := by
  cases resolution with
  | «local» b => exact bind (test_ p _ _) fun _ => local_ p fr b
  | declaration i => exact bind (test_ p _ _) fun _ => bind (require_ p _ _) fun _ => pure_ p id _
  | builtinFunction | builtinBoolean => exact bind (test_ p _ _) fun _ => pure_ p id _

theorem expression (p : List Cell) (fr : Frame) (f g) (i : ExpressionId)
    (child : ∀ own op, Sim p id (f own op) (g own op)) :
    Sim p id (expressionStep fr f i) (expressionStep (frame p.length fr) g i) := by
  unfold expressionStep
  exact bind (require_ p _ _) fun _ => bind (require_ p _ _) fun _ => bind (child _ _) fun _ => coercions p _ _

/-- Every form but a lambda: a closure holds locations, which the prefix shifts. -/
theorem form_ (p : List Cell) (fr : Frame) (x y xs ys iv jv ic jc own op)
    (one : ∀ e, Sim p id (x e) (y e)) (many : ∀ es, Sim p id (xs es) (ys es))
    (body : ∀ b d vs, Sim p id (iv b d vs) (jv b d vs))
    (closure : ∀ fn vs, Sim p id (ic fn vs) (jc fn vs))
    (notLambda : ∀ ps r b, op ≠ .lambda ps r b) :
    Sim p id (formStep fr x xs iv ic own op) (formStep (frame p.length fr) y ys jv jc own op) := by
  cases op
  case lambda => exact absurd rfl (notLambda _ _ _)
  case literal => exact bind (test_ p _ _) fun _ => require_ p _ _
  case integerLiteral => exact integer p fr _ _ _
  case fromIntegerLiteral =>
    dsimp only [formStep]
    split
    · exact bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ =>
        pure_ p id _
    · split
      · exact integer p fr _ _ _
      · exact bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ => bind (require_ p _ _) fun _ =>
          bind (require_ p _ _) fun _ => body _ _ _
  case reference => exact reference p fr _ _
  case group => exact bind (test_ p _ _) fun _ => one _
  case tuple => exact bind (test_ p _ _) fun _ => bind (many _) fun _ => pure_ p id _
  case unary => exact bind (test_ p _ _) fun _ => bind (one _) fun _ => require_ p _ _
  case binary l op r =>
    apply bind (test_ p _ _); intro _
    apply bind (one l); intro v
    dsimp only [id]
    cases h : shortCircuit? op v with
    | some res => exact pure_ p id res
    | none => exact bind (test_ p _ _) fun _ => bind (one r) fun w => binary p _ _ _ _
  case conditional co yes no =>
    apply bind (test_ p _ _); intro _
    apply bind (one co); intro v
    cases v <;> try exact refuse_ p id _
    rename_i b
    cases b <;> exact one _
  case constructor => exact bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ => bind (many _) fun _ => pure_ p id _
  case member =>
    apply bind (test_ p _ _); intro _
    apply bind (one _); intro v
    cases v <;> first | exact refuse_ p id _ | exact require_ p _ _
  case proxy => exact bind (test_ p _ _) fun _ => pure_ p id _
  case stringPrim => exact bind (test_ p _ _) fun _ => bind (many _) fun _ => strings p _ _
  case methodCall => exact bind (many _) fun _ => bind (require_ p _ _) fun _ => body _ _ _
  case fromInteger =>
    dsimp only [formStep]
    apply bind (require_ p _ _); intro _
    apply bind (test_ p _ _); intro _
    split
    · exact bind (test_ p _ _) fun _ => bind (one _) fun _ => bind (require_ p _ _) fun _ =>
        require_ p _ _
    · exact bind (one _) fun _ => bind (require_ p _ _) fun _ => bind (require_ p _ _) fun _ =>
        body _ _ _
  case call c args resolution =>
    cases resolution
    case builtinFunction => exact bind (test_ p _ _) fun _ => bind (many _) fun _ => builtin p _ _
    case declaration =>
      exact bind (require_ p _ _) fun _ => bind (test_ p _ _) fun _ => bind (test_ p _ _) fun _ =>
        bind (many _) fun _ => bind (require_ p _ _) fun _ => bind (require_ p _ _) fun _ => body _ _ _
    case indirect metadata =>
      apply bind (test_ p _ _)
      intro _
      apply bind (test_ p _ _)
      intro _
      apply bind (test_ p _ _)
      intro _
      apply bind (one c)
      intro callable
      dsimp only [id]
      apply bind (test_ p _ _)
      intro _
      apply bind (many args)
      intro vs
      dsimp only [id]
      apply bind (test_ p _ _)
      intro _
      cases callable <;> first
        | exact refuse_ p id _
        | exact builtin p _ _
        | exact bind (require_ p _ _) fun _ => body _ _ _
        | exact closure _ _
  all_goals exact refuse_ p id _
end Solcore.Prove.Determinism.Test.Prefix
