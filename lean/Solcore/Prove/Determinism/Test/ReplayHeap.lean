import Solcore.Prove.Eval.Evaluator

/-! In a replayed call the source locals start at zero. Prepending the caller's private
cells shifts their locations and leaves every word read or written through them intact. -/

namespace Solcore.Prove.Determinism.Test.Prefix
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

def heap (pad : List Cell) (h : Heap) : Heap := { h with cells := pad ++ h.cells }
def loc (n : Nat) (l : Location) : Location := ⟨n + l.index⟩
def env (n : Nat) (e : Environment) : Environment := e.map fun (b,l) => (b,loc n l)
def frame (n : Nat) (f : Frame) : Frame := { f with environment := env n f.environment }
def control (n : Nat) : ControlOutcome → ControlOutcome
  | .fallthrough e => .fallthrough (env n e)
  | .breaking e => .breaking (env n e)
  | .continuing e => .continuing (env n e)
  | .returned v => .returned v
  | .fault r => .fault r
def stmt (n : Nat) (x : Eval.StatementResult) : Eval.StatementResult := (x.1, control n x.2)
def item (n : Nat) (x : ItemResult) : ItemResult := (x.1, env n x.2)

def Sim (pad : List Cell) (f : α → β) (a : EvalM α) (b : EvalM β) : Prop :=
  ∀ h {r k}, a.outcome h = some (r,k) → b.outcome (heap pad h) = some (r.map f,heap pad k)

theorem bind (first : Sim pad f a b) (later : ∀ v, Sim pad g (next v) (last (f v))) :
    Sim pad g (a >>= next) (b >>= last) := by
  intro h r k run
  rw [EvalM.outcome_bind] at run ⊢
  cases eq : a.outcome h with
  | none => rw [eq] at run; cases run
  | some z =>
    obtain ⟨result, middle⟩ := z
    rw [eq] at run
    rw [first h eq]
    cases result with
    | ok v => exact later v middle run
    | error e => cases run; rfl

theorem pure_ (p : List Cell) (f : α → β) (v : α) : Sim p f (pure v) (pure (f v)) := by
  intro h r k run; cases run; rfl
theorem refuse_ (p : List Cell) (f : α → β) (why : Refusal) :
    Sim p f (refuse why) (refuse why) := by intro h r k run; cases run; rfl
theorem fault_ (p : List Cell) (f : α → β) (why : SemanticFault) :
    Sim p f (fault why) (fault why) := by intro h r k run; cases run; rfl
theorem require_ (p : List Cell) (v : Option α) (why : Refusal) : Sim p id (require v why) (require v why) := by
  cases v <;> first | exact pure_ p id _ | exact refuse_ p id _
theorem test_ (p : List Cell) (v : Bool) (why : Refusal) : Sim p id (test v why) (test v why) := by
  cases v <;> first | exact pure_ p id _ | exact refuse_ p id _

theorem lookup (n) (b : Resolved.LocalId) (e : Environment) :
    lookupLocal? (env n e) b = (lookupLocal? e b).map (loc n) := by
  induction e with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,l⟩ := x
    simp only [env, List.map_cons, lookupLocal?]
    split <;> first | rfl | exact ih

theorem read (pad : List Cell) (h : Heap) (l : Location) :
    readCell? (heap pad h) (loc pad.length l) = readCell? h l := by
  simp [readCell?, heap, loc, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem write (pad : List Cell) (h : Heap) (l : Location) (v : Option Value) :
    writeValue? (heap pad h) (loc pad.length l) v = (writeValue? h l v).map (heap pad) := by
  unfold writeValue?
  simp only [heap, loc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.set_append_right _ _ (Nat.le_add_right _ _)]
  cases h.cells[l.index]? <;> rfl

theorem allocate_ (pad : List Cell) (ty : TypeSystem.Ty) (v : Option Value) :
    Sim pad (loc pad.length) (allocate ty v) (allocate ty v) := by
  intro h r k eq
  cases eq
  change some (Except.ok (ε := Stop) (Location.mk (pad ++ h.cells).length),
    Heap.mk ((pad ++ h.cells) ++ [⟨ty, v, none⟩]) h.evm) = _
  simp [heap, loc, allocateCell, List.append_assoc, Except.map]

theorem get_ (p : List Cell) : Sim p (heap p) get get := by intro h r k run; cases run; rfl
theorem set_ (p : List Cell) (h : Heap) : Sim p id (set h) (set (heap p h)) := by
  intro h r k run; cases run; rfl
theorem requireMap (p : List Cell) (f : α → β) (v : Option α) (why : Refusal) :
    Sim p f (require v why) (require (v.map f) why) := by
  cases v <;> first | exact pure_ p f _ | exact refuse_ p f _

theorem binders (p : List Cell) (e : Environment) (bs : List TypedBinder) (vs : List Value) :
    Sim p (env p.length) (allocateBinders e bs vs) (allocateBinders (env p.length e) bs vs) := by
  induction bs generalizing e vs with
  | nil => cases vs <;> first | exact pure_ p _ _ | exact refuse_ p _ _
  | cons b bs ih =>
    cases vs with
    | nil => exact refuse_ p _ _
    | cons v vs => exact bind (allocate_ p _ _) (fun l => ih ((b.id,l)::e) vs)

theorem local_ (p : List Cell) (fr : Frame) (b : Resolved.LocalId) :
    Sim p id (evalLocal fr b) (evalLocal (frame p.length fr) b) := by
  simp only [evalLocal, frame, lookup]
  apply bind (requireMap p _ _ _); intro l
  apply bind (get_ p); intro h
  rw [read]
  apply bind (require_ p _ _); intro c
  apply bind (test_ p _ _); intro _
  dsimp only [id]
  obtain ⟨ty, v, g⟩ := c
  cases v with
  | some v => exact pure_ p id _
  | none =>
    cases ty <;> try exact refuse_ p id _
    simp only [write]
    apply bind (requireMap p _ _ _); intro k
    apply bind (set_ p k); intro _
    exact pure_ p id _

theorem resolve (p : List Cell) (fr : Frame) (target : PlaceResolution) :
    Sim p (fun (l,c) => (loc p.length l,c)) (resolveLocal fr target) (resolveLocal (frame p.length fr) target) := by
  simp only [resolveLocal, frame, lookup]
  apply bind (test_ p _ _); intro _
  apply bind (requireMap p _ _ _); intro l
  apply bind (get_ p); intro h
  rw [read]
  apply bind (require_ p _ _); intro c
  apply bind (test_ p _ _); intro _
  exact pure_ p _ _

theorem writeLocal_ (p : List Cell) (l : Location) (ty : TypeSystem.Ty) (v : Value) :
    Sim p id (writeLocal l ty v) (writeLocal (loc p.length l) ty v) := by
  unfold writeLocal
  apply bind (get_ p); intro h
  rw [read, write]
  apply bind (require_ p _ _); intro c
  apply bind (test_ p _ _); intro _
  apply bind (test_ p _ _); intro _
  apply bind (requireMap p _ _ _); intro k
  exact set_ p k

theorem localList (p : List Cell) (e : Environment) (ls : List Resolved.LocalId) :
    assemblyLocals? (env p.length e) ls = (assemblyLocals? e ls).map (List.map (loc p.length)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [assemblyLocals?, List.mapM_cons, lookup] at ih ⊢
    rw [ih]
    cases lookupLocal? e l <;> cases List.mapM (lookupLocal? e) ls <;> rfl

theorem reads (p : List Cell) (h : Heap) (ls : List Location) :
    assemblyReads? (heap p h) (ls.map (loc p.length)) = assemblyReads? h ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [assemblyReads?, List.map_cons, List.mapM_cons, read] at ih ⊢
    rw [ih]

theorem stores (p : List Cell) (h : Heap) (ls : List Location) (src : Evm.Yul.Source) (n : Nat) :
    assemblyStores? src n (heap p h) (ls.map (loc p.length)) = (assemblyStores? src n h ls).map (heap p) := by
  induction ls generalizing n h with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, assemblyStores?, write]
    cases src n with
    | none => exact ih h (n+1)
    | some w =>
      dsimp only
      cases eq : writeValue? h l (some (.word w)) with
      | none => rfl
      | some k => exact ih k (n+1)

end Solcore.Prove.Determinism.Test.Prefix
