import Solcore.Evm.Yul.Eval
import Solcore.Evm.ObjectLaws

/-!
# Runs that call no labelled builtin

A block that calls none of `datasize`, `dataoffset`, `setimmutable`, `loadimmutable` and
`linkersymbol` with its label runs the same whatever the frame's object view
(`Block.run_withView`): the view it starts with is the view it ends with, and nothing else
differs. The proof is a simulation (`Plan.Sim`) through calls and loop iterations, each of
which runs an object-free body.
-/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

mutual
  /-- No labelled builtin is called with its label, so no evaluation reads an object view. -/
  def Expr.objectFree : Expr → Bool
    | .lit _ | .var _ => true
    | .call c args => !isObjectName c args && args.objectFree

  def Args.objectFree : Args → Bool
    | .nil => true
    | .cons e es => e.objectFree && es.objectFree
end

mutual
  /-- No statement calls a labelled builtin with its label. -/
  def Stmt.objectFree : Stmt → Bool
    | .block b | .function _ _ _ b => b.objectFree
    | .let_ _ none | .leave | .break_ | .continue_ => true
    | .let_ _ (some e) | .assign _ e | .expr e => e.objectFree
    | .if_ e b => e.objectFree && b.objectFree
    | .switch e cs => e.objectFree && cs.objectFree
    | .for_ init cond post body =>
      init.objectFree && cond.objectFree && post.objectFree && body.objectFree

  def Block.objectFree : Block → Bool
    | .nil => true
    | .cons st b => st.objectFree && b.objectFree

  def Cases.objectFree : Cases → Bool
    | .nil => true
    | .default_ b => b.objectFree
    | .cons _ b cs => b.objectFree && cs.objectFree
end

/-- Every function in scope has an object-free body. -/
def Functions.ObjectFree (env : Functions) : Prop :=
  ∀ scope ∈ env, ∀ d ∈ scope, d.body.objectFree = true

def Frame.withView (f : Frame) (v : Option ObjectView) : Frame :=
  { f with state := f.state.withView v }

def Invocation.withView (i : Invocation) (v : Option ObjectView) : Invocation :=
  { i with state := i.state.withView v }

def Iteration.withView (i : Iteration) (v : Option ObjectView) : Iteration :=
  { i with frame := i.frame.withView v }

def Invocation.Free (i : Invocation) : Prop :=
  i.fn.body.objectFree = true ∧ i.env.ObjectFree

def Iteration.Free (i : Iteration) : Prop :=
  i.cond.objectFree = true ∧ i.post.objectFree = true ∧ i.body.objectFree = true ∧
    i.env.ObjectFree

def valuesView (v : Option ObjectView) (x : Values) : Values := (x.1, x.2.withView v)

def controlView (v : Option ObjectView) (x : Control) : Control := (x.1, x.2.withView v)

def Outcome.withView : Outcome → Option ObjectView → Outcome
  | .done src s, v => .done src (s.withView v)
  | .halt h s, v => .halt h (s.withView v)
  | .refused why, _ => .refused why
  | .outOfFuel, _ => .outOfFuel

variable {α β : Type}

/-- `q` is `p` run from states with the view `v`: the same steps, each state with `v`. -/
def Plan.Sim (v : Option ObjectView) (m : α → α) : Plan α → Plan α → Prop
  | .ok a, q => q = .ok (m a)
  | .halt h s, q => q = .halt h (s.withView v)
  | .refused r, q => q = .refused r
  | .call i k, q => ∃ k', q = .call (i.withView v) k' ∧ i.Free ∧
      ∀ x, Plan.Sim v m (k x) (k' (valuesView v x))
  | .loop i k, q => ∃ k', q = .loop (i.withView v) k' ∧ i.Free ∧
      ∀ x, Plan.Sim v m (k x) (k' (controlView v x))

private theorem sim_bind {v : Option ObjectView} {m : α → α} {m' : β → β} {p q : Plan α}
    {k k' : α → Plan β} (hp : p.Sim v m q) (hk : ∀ a, (k a).Sim v m' (k' (m a))) :
    (p.bind k).Sim v m' (q.bind k') := by
  induction p generalizing q with
  | ok a => subst hp; exact hk a
  | halt h s => subst hp; rfl
  | refused r => subst hp; rfl
  | call i next ih =>
    obtain ⟨next', rfl, free, hn⟩ := hp
    exact ⟨_, rfl, free, fun x => ih x (hn x)⟩
  | loop i next ih =>
    obtain ⟨next', rfl, free, hn⟩ := hp
    exact ⟨_, rfl, free, fun x => ih x (hn x)⟩

private theorem sim_checked {v : Option ObjectView} {m : β → β} {x : Except Reason α}
    {k k' : α → Plan β} (hk : ∀ a, (k a).Sim v m (k' a)) :
    (checked x k).Sim v m (checked x k') := by
  cases x with
  | ok a => exact hk a
  | error => rfl

private theorem sim_one {v : Option ObjectView} {m : α → α} {context : String} {p : Values}
    {k k' : Word → State → Plan α} (hk : ∀ w s, (k w s).Sim v m (k' w (s.withView v))) :
    (one context p k).Sim v m (one context (valuesView v p) k') := by
  obtain ⟨ws, s⟩ := p
  match ws with
  | [w] => exact hk w s
  | [] => rfl
  | _ :: _ :: _ => rfl

theorem Frame.write_withView (f : Frame) (env : Functions) (d : Bool) (x : Var) (w : Word)
    (v : Option ObjectView) :
    (f.withView v).write env d x w = (f.write env d x w).map (·.withView v) := by
  cases x with
  | source i =>
    simp only [Frame.write, Frame.withView]
    by_cases h : f.inFunction = true
    · simp only [h, ite_true]; rfl
    · simp only [h]; rfl
  | yul n =>
    unfold Frame.write
    rw [show (f.withView v).names = f.names from rfl,
      show (f.withView v).hidden = f.hidden from rfl]
    cases d
    · by_cases known : n ∈ f.names
      · simp only [Bool.false_eq_true, ↓reduceIte, known]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, known]; rfl
    · by_cases taken :
          (decide (n ∈ f.names) || decide (n ∈ f.hidden) || (env.lookup n).isSome) = true
      · simp only [↓reduceIte, taken]; rfl
      · simp only [↓reduceIte, taken]; rfl

theorem Frame.writeMany_withView (f : Frame) (env : Functions) (d : Bool) (context : String)
    (vs : List Var) (ws : List Word) (v : Option ObjectView) :
    (f.withView v).writeMany env d context vs ws =
      (f.writeMany env d context vs ws).map (·.withView v) := by
  unfold Frame.writeMany
  split
  · rfl
  · have go (pairs : List (Var × Word)) (g : Frame) :
        Frame.writeMany.go env d (g.withView v) pairs =
          (Frame.writeMany.go env d g pairs).map (·.withView v) := by
      induction pairs generalizing g with
      | nil => rfl
      | cons pair rest ih =>
        obtain ⟨x, w⟩ := pair
        simp only [Frame.writeMany.go]
        split
        · rfl
        · rw [Frame.write_withView]
          cases g.write env d x w with
          | error => rfl
          | ok next => exact ih next
    exact go _ f

theorem Frame.read_withView (f : Frame) (x : Var) (v : Option ObjectView) :
    (f.withView v).read x = f.read x := by
  cases x <;> rfl

theorem Functions.lookup_free {env : Functions} (free : env.ObjectFree) {n : String}
    {fn : Definition} {lexical : Functions} (h : env.lookup n = some (fn, lexical)) :
    fn.body.objectFree = true ∧ lexical.ObjectFree := by
  induction env with
  | nil => cases h
  | cons scope outer ih =>
    unfold Functions.lookup at h
    split at h
    · rename_i found hfind
      cases h
      exact ⟨free scope List.mem_cons_self fn (List.mem_of_find?_eq_some hfind), free⟩
    · exact ih (fun sc hs d hd => free sc (List.mem_cons_of_mem _ hs) d hd) h

theorem Block.definitions_free : (b : Block) → b.objectFree = true → (hidden : List String) →
    ∀ d ∈ b.definitions hidden, d.body.objectFree = true
  | .nil, _, _, d, hd => by simp [Block.definitions] at hd
  | .cons st tail, h, hidden, d, hd => by
    simp only [Block.objectFree, Bool.and_eq_true] at h
    obtain ⟨hs, ht⟩ := h
    cases st with
    | function name ps rs body =>
      simp only [Block.definitions, List.mem_cons] at hd
      rcases hd with rfl | hd
      · simpa [Stmt.objectFree] using hs
      · exact Block.definitions_free tail ht hidden d hd
    | let_ vs _ =>
      simp only [Block.definitions] at hd
      exact Block.definitions_free tail ht _ d hd
    | _ =>
      simp only [Block.definitions] at hd
      exact Block.definitions_free tail ht hidden d hd

theorem Block.functions_free (b : Block) (hb : b.objectFree = true) (outer : Functions)
    (ho : outer.ObjectFree) (f : Frame) (inner : Functions)
    (h : b.functions outer f = .ok inner) : inner.ObjectFree := by
  unfold Block.functions at h
  dsimp only at h
  split at h
  · cases h; exact ho
  · have check : ∀ (ds : List Definition) (seen : List String),
        Block.functions.check outer (b.definitions (f.names ++ f.hidden)) seen ds = .ok inner →
          inner = b.definitions (f.names ++ f.hidden) :: outer := by
      intro ds
      induction ds with
      | nil => intro seen h; unfold Block.functions.check at h; cases h; rfl
      | cons d ds ih =>
        intro seen h
        unfold Block.functions.check at h
        split at h
        · cases h
        · exact ih _ h
    rw [check _ _ h]
    intro scope hs d hd
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Block.definitions_free b hb _ d hd
    · exact ho scope hs d hd

private theorem opcode_sim (r : Result) (v : Option ObjectView) :
    (opcodeResult r).Sim v (valuesView v) (opcodeResult (r.withView v)) := by
  cases r <;> rfl

private theorem invoke_sim (env : Functions) (free : env.ObjectFree) (c : Callee) (p : Values)
    (v : Option ObjectView) :
    (invoke env c p).Sim v (valuesView v) (invoke env c (valuesView v p)) := by
  obtain ⟨ws, s⟩ := p
  cases c with
  | opcode op =>
    show (opcodeResult (op.run ws s)).Sim v _ (opcodeResult (op.run ws (s.withView v)))
    rw [Opcode.run_withView]
    exact opcode_sim ..
  | function n =>
    show (invoke env (.function n) (ws, s)).Sim v _ (invoke env (.function n) (ws, s.withView v))
    dsimp only [invoke]
    cases h : env.lookup n with
    | none => rfl
    | some pair =>
      obtain ⟨fn, lexical⟩ := pair
      obtain ⟨hb, hl⟩ := Functions.lookup_free free h
      dsimp only
      by_cases arity : (fn.params.length != ws.length) = true
      · simp only [arity, ↓reduceIte]; rfl
      · simp only [arity, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, ⟨hb, hl⟩, fun _ => rfl⟩

mutual
  private theorem expr_sim (e : Expr) (env : Functions) (free : env.ObjectFree) (f : Frame)
      (v : Option ObjectView) (h : e.objectFree = true) :
      (e.eval env f).Sim v (valuesView v) (e.eval env (f.withView v)) := by
    cases e with
    | lit l =>
      rw [Expr.eval.eq_1, Expr.eval.eq_1]
      exact sim_checked fun _ => rfl
    | var x =>
      rw [Expr.eval.eq_2, Expr.eval.eq_2, Frame.read_withView]
      exact sim_checked fun _ => rfl
    | call c es =>
      simp only [Expr.objectFree, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hn, hes⟩ := h
      rw [Expr.eval.eq_3, Expr.eval.eq_3]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact sim_bind (args_sim es env free f v hes) fun p => invoke_sim env free c p v
  private theorem args_sim (es : Args) (env : Functions) (free : env.ObjectFree) (f : Frame)
      (v : Option ObjectView) (h : es.objectFree = true) :
      (es.eval env f).Sim v (valuesView v) (es.eval env (f.withView v)) := by
    cases es with
    | nil => rfl
    | cons e tail =>
      simp only [Args.objectFree, Bool.and_eq_true] at h
      obtain ⟨he, ht⟩ := h
      rw [Args.eval.eq_2, Args.eval.eq_2]
      apply sim_bind (args_sim tail env free f v ht)
      intro ⟨ws, s⟩
      exact sim_bind (expr_sim e env free { f with state := s } v he) fun _ =>
        sim_one fun _ _ => rfl
end

private theorem sim_checked_map {m : β → β} {v : Option ObjectView} {x : Except Reason Frame}
    {k k' : Frame → Plan β} (hk : ∀ g, (k g).Sim v m (k' (g.withView v))) :
    (checked x k).Sim v m (checked (x.map (·.withView v)) k') := by
  cases x with
  | error => rfl
  | ok g => exact hk g

private theorem writeValues_sim (env : Functions) (f : Frame) (d : Bool) (vs : List Var)
    (ws : List Word)
    (s : State) (v : Option ObjectView) :
    (writeValues env f d vs (ws, s)).Sim v (controlView v)
      (writeValues env (f.withView v) d vs (ws, s.withView v)) := by
  have hw := Frame.writeMany_withView ({ f with state := s } : Frame) env d
    (if d then "let" else "assignment") vs ws v
  unfold writeValues
  dsimp only
  erw [hw]
  exact sim_checked_map fun _ => rfl

private theorem withScope_sim (b : Block) (hb : b.objectFree = true) (env : Functions)
    (henv : env.ObjectFree) (f : Frame) (v : Option ObjectView) {k k' : Functions → Plan Control}
    (hk : ∀ inner, inner.ObjectFree → (k inner).Sim v (controlView v) (k' inner)) :
    (withScope b env f k).Sim v (controlView v) (withScope b env (f.withView v) k') := by
  unfold withScope
  rw [show b.functions env (f.withView v) = b.functions env f from rfl]
  cases h : b.functions env f with
  | error => rfl
  | ok inner =>
    exact sim_bind (hk inner (Block.functions_free b hb env henv f inner h)) fun _ => rfl

private theorem loopTest_sim (env : Functions) (henv : env.ObjectFree) (cond : Expr)
    (post body : Block)
    (hc : cond.objectFree = true) (hp : post.objectFree = true) (hb : body.objectFree = true)
    (f : Frame) (v : Option ObjectView) :
    (loopTest env cond post body f).Sim v (controlView v)
      (loopTest env cond post body (f.withView v)) := by
  unfold loopTest
  apply sim_bind (expr_sim cond env henv f v hc)
  intro p
  apply sim_one
  intro w s
  by_cases hw : w = Word.zero
  · simp only [hw, ↓reduceIte]; rfl
  · simp only [hw, ↓reduceIte]
    exact ⟨_, rfl, ⟨hc, hp, hb, henv⟩, fun _ => rfl⟩

mutual
  private theorem stmt_sim (st : Stmt) (env : Functions) (henv : env.ObjectFree) (f : Frame)
      (v : Option ObjectView) (h : st.objectFree = true) :
      (st.eval env f).Sim v (controlView v) (st.eval env (f.withView v)) := by
    cases st with
    | block b =>
      rw [Stmt.eval.eq_1, Stmt.eval.eq_1]
      exact withScope_sim b h env henv f v fun inner hi => seq_sim b inner hi f v h
    | let_ vs init =>
      cases init with
      | none =>
        rw [Stmt.eval.eq_2, Stmt.eval.eq_2]
        exact writeValues_sim ..
      | some e =>
        rw [Stmt.eval.eq_3, Stmt.eval.eq_3]
        exact sim_bind (expr_sim e env henv f v h) fun _ => writeValues_sim ..
    | assign vs e =>
      rw [Stmt.eval.eq_4, Stmt.eval.eq_4]
      exact sim_bind (expr_sim e env henv f v h) fun _ => writeValues_sim ..
    | expr e =>
      rw [Stmt.eval.eq_5, Stmt.eval.eq_5]
      apply sim_bind (expr_sim e env henv f v h)
      intro ⟨ws, s⟩
      dsimp only [valuesView]
      by_cases empty : ws.isEmpty = true
      · simp only [empty, ↓reduceIte]; rfl
      · simp only [empty, Bool.false_eq_true, ↓reduceIte]; rfl
    | if_ e b =>
      simp only [Stmt.objectFree, Bool.and_eq_true] at h
      obtain ⟨he, hb⟩ := h
      rw [Stmt.eval.eq_6, Stmt.eval.eq_6]
      apply sim_bind (expr_sim e env henv f v he)
      intro p
      apply sim_one
      intro w s
      by_cases hw : w = Word.zero
      · simp only [hw, ↓reduceIte]; rfl
      · simp only [hw, ↓reduceIte]
        exact withScope_sim b hb env henv _ v fun inner hi => seq_sim b inner hi _ v hb
    | switch e cs =>
      simp only [Stmt.objectFree, Bool.and_eq_true] at h
      obtain ⟨he, hc⟩ := h
      rw [Stmt.eval.eq_7, Stmt.eval.eq_7]
      apply sim_bind (expr_sim e env henv f v he)
      intro p
      exact sim_one fun w s => sim_checked fun _ => cases_sim cs env henv _ w v hc
    | for_ init cond post body =>
      simp only [Stmt.objectFree, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hi, hc⟩, hp⟩, hb⟩ := h
      rw [Stmt.eval.eq_8, Stmt.eval.eq_8]
      by_cases fn : init.hasFunction = true
      · simp only [fn, ↓reduceIte]; rfl
      · simp only [fn, Bool.false_eq_true, ↓reduceIte]
        apply withScope_sim init hi env henv f v
        intro inner hinner
        apply sim_bind (seq_sim init inner hinner f v hi)
        intro ⟨mode, g⟩
        cases mode
        · exact loopTest_sim inner hinner cond post body hc hp hb g v
        all_goals rfl
    | function | leave | break_ | continue_ => rfl

  private theorem seq_sim (b : Block) (env : Functions) (henv : env.ObjectFree) (f : Frame)
      (v : Option ObjectView) (h : b.objectFree = true) :
      (b.seq env f).Sim v (controlView v) (b.seq env (f.withView v)) := by
    cases b with
    | nil => rfl
    | cons st tail =>
      simp only [Block.objectFree, Bool.and_eq_true] at h
      obtain ⟨hs, ht⟩ := h
      rw [Block.seq.eq_2, Block.seq.eq_2]
      apply sim_bind (stmt_sim st env henv f v hs)
      intro ⟨mode, g⟩
      cases mode
      · exact seq_sim tail env henv g v ht
      all_goals rfl

  private theorem cases_sim (cs : Cases) (env : Functions) (henv : env.ObjectFree) (f : Frame)
      (w : Word)
      (v : Option ObjectView) (h : cs.objectFree = true) :
      (cs.eval env f w).Sim v (controlView v) (cs.eval env (f.withView v) w) := by
    cases cs with
    | nil => rfl
    | default_ b =>
      rw [Cases.eval.eq_2, Cases.eval.eq_2]
      exact withScope_sim b h env henv f v fun inner hi => seq_sim b inner hi f v h
    | cons l b rest =>
      simp only [Cases.objectFree, Bool.and_eq_true] at h
      obtain ⟨hb, hr⟩ := h
      rw [Cases.eval.eq_3, Cases.eval.eq_3]
      apply sim_checked
      intro x
      by_cases hx : w = x
      · simp only [hx, ↓reduceIte]
        exact withScope_sim b hb env henv f v fun inner hi => seq_sim b inner hi f v hb
      · simp only [hx, ↓reduceIte]
        exact cases_sim rest env henv f w v hr
end

theorem Block.eval_sim (b : Block) (h : b.objectFree = true) (env : Functions)
    (henv : env.ObjectFree) (f : Frame) (v : Option ObjectView) :
    (b.eval env f).Sim v (controlView v) (b.eval env (f.withView v)) :=
  withScope_sim b h env henv f v fun inner hi => seq_sim b inner hi f v h

theorem Invocation.eval_sim (i : Invocation) (free : i.Free) (v : Option ObjectView) :
    i.eval.Sim v (valuesView v) (i.withView v).eval := by
  obtain ⟨hb, henv⟩ := free
  have hw := Frame.writeMany_withView
    ({ source := fun _ => none, state := i.state, inFunction := true,
       hidden := i.fn.hidden } : Frame)
    i.env true i.fn.name ((i.fn.params ++ i.fn.rets).map Var.yul)
    (i.args ++ List.replicate i.fn.rets.length Word.zero) v
  unfold Invocation.eval
  dsimp only
  erw [hw]
  apply sim_checked_map
  intro g
  apply sim_bind (Block.eval_sim i.fn.body hb i.env henv g v)
  intro ⟨mode, h⟩
  cases mode <;> rfl

theorem Iteration.eval_sim (i : Iteration) (free : i.Free) (v : Option ObjectView) :
    i.eval.Sim v (controlView v) (i.withView v).eval := by
  obtain ⟨hc, hp, hb, henv⟩ := free
  unfold Iteration.eval
  apply sim_bind (Block.eval_sim i.body hb i.env henv i.frame v)
  intro ⟨mode, f⟩
  have post : ((i.post.eval i.env f).bind fun (postMode, g) => match postMode with
        | .regular => loopTest i.env i.cond i.post i.body g
        | .leave => .ok (.leave, g)
        | m => .refused (.control "for post" m)).Sim v (controlView v)
      ((i.post.eval i.env (f.withView v)).bind fun (postMode, g) => match postMode with
        | .regular => loopTest i.env i.cond i.post i.body g
        | .leave => .ok (.leave, g)
        | m => .refused (.control "for post" m)) := by
    apply sim_bind (Block.eval_sim i.post hp i.env henv f v)
    intro ⟨pm, g⟩
    cases pm
    · exact loopTest_sim i.env henv i.cond i.post i.body hc hp hb g v
    all_goals rfl
  cases mode
  · exact post
  · rfl
  · rfl
  · exact post

theorem Plan.finish_sim (v : Option ObjectView) (n : Nat) :
    ∀ (p q : Plan Control), p.Sim v (controlView v) q →
      q.finish n = (p.finish n).withView v := by
  induction n with
  | zero =>
    intro p q h
    cases p with
    | ok a => obtain ⟨mode, f⟩ := a; subst h; cases mode <;> rfl
    | halt => subst h; rfl
    | refused => subst h; rfl
    | call i k => obtain ⟨k', rfl, _, _⟩ := h; rfl
    | loop i k => obtain ⟨k', rfl, _, _⟩ := h; rfl
  | succ n ih =>
    intro p q h
    cases p with
    | ok a => obtain ⟨mode, f⟩ := a; subst h; cases mode <;> rfl
    | halt => subst h; rfl
    | refused => subst h; rfl
    | call i k =>
      obtain ⟨k', rfl, free, hk⟩ := h
      exact ih _ _ (sim_bind (i.eval_sim free v) hk)
    | loop i k =>
      obtain ⟨k', rfl, free, hk⟩ := h
      exact ih _ _ (sim_bind (i.eval_sim free v) hk)

/-- A block that calls none of the labelled builtins with a label runs the same whatever the
object view: the view a run starts with is the view it ends with, and nothing else differs. -/
theorem Block.run_withView (b : Block) (h : b.objectFree = true) (n : Nat) (src : Source)
    (s : State) (v : Option ObjectView) :
    b.run n src (s.withView v) = (b.run n src s).withView v :=
  Plan.finish_sim v n _ _ (b.eval_sim h [] (fun _ h => nomatch h) { source := src, state := s } v)

end Solcore.Evm.Yul
