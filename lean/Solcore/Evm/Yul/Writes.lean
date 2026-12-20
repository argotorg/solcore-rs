import Solcore.Evm.Yul.Eval

/-! A frame rule for the enclosing function's binders. A Yul call can change EVM
state, but its result contains only return words and that EVM state. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

mutual
  def Stmt.mayWrite (i : Nat) : Stmt → Bool
    | .let_ vs _ | .assign vs _ => vs.contains (.source i)
    | .block b | .if_ _ b => b.mayWrite i
    | .switch _ cs => cs.mayWrite i
    | .for_ init _ post body => init.mayWrite i || post.mayWrite i || body.mayWrite i
    | .expr _ | .function .. | .leave | .break_ | .continue_ => false

  def Block.mayWrite (i : Nat) : Block → Bool
    | .nil => false
    | .cons st tail => st.mayWrite i || tail.mayWrite i

  def Cases.mayWrite (i : Nat) : Cases → Bool
    | .nil => false
    | .default_ b => b.mayWrite i
    | .cons _ b rest => b.mayWrite i || rest.mayWrite i
end

private abbrev Agrees (i : Nat) (f : Frame) (v : Control) := v.2.source i = f.source i

/-- The promise made by one suspended iteration, including all later iterations. -/
private def Iteration.preserves (i : Nat) (it : Iteration) (v : Control) : Prop :=
  it.body.mayWrite i = false → it.post.mayWrite i = false → Agrees i it.frame v

variable {α β : Type}

/-- Calls may return any words and state. Only the loop resumption needs a frame promise. -/
private def Plan.Ensures (i : Nat) (P : α → Prop) : Plan α → Prop
  | .ok a => P a
  | .halt .. | .refused .. => True
  | .call _ k => ∀ v, (k v).Ensures i P
  | .loop it k => ∀ v, it.preserves i v → (k v).Ensures i P

private theorem any_result (i : Nat) (p : Plan α) {P : α → Prop} (all : ∀ x, P x) :
    p.Ensures i P := by
  induction p with
  | ok => apply all
  | halt | refused => trivial
  | call _ _ ih => exact ih
  | loop _ _ ih => exact fun v _ => ih v

private theorem bind_result {i : Nat} {p : Plan α} {k : α → Plan β} {P : α → Prop} {Q : β → Prop}
    (hp : p.Ensures i P) (hk : ∀ v, P v → (k v).Ensures i Q) : (p.bind k).Ensures i Q := by
  induction p with
  | ok => exact hk _ hp
  | halt | refused => trivial
  | call _ _ ih => exact fun v => ih v (hp v)
  | loop _ _ ih => exact fun v h => ih v (hp v h)

private theorem bind_any (i : Nat) (p : Plan α) {k : α → Plan β} {Q : β → Prop}
    (hk : ∀ v, (k v).Ensures i Q) : (p.bind k).Ensures i Q :=
  bind_result (any_result i p (P := fun _ => True) (fun _ => trivial)) (fun v _ => hk v)

private theorem checked_result {x : Except Reason α} {k : α → Plan β} {i : Nat} {P : β → Prop}
    (hk : ∀ v, x = .ok v → (k v).Ensures i P) : (checked x k).Ensures i P := by
  cases x <;> first | apply hk _ rfl | trivial

private theorem one_result {p : Values} {k : Word → State → Plan α} {i : Nat} {P : α → Prop}
    {context : String} (hk : ∀ w s, (k w s).Ensures i P) : (one context p k).Ensures i P := by
  unfold one
  split <;> first | apply hk | trivial

private theorem write_other {env : Functions} {f g : Frame} {d : Bool} {v : Var} {w : Word}
    {i : Nat} (outside : v ≠ .source i) (h : f.write env d v w = .ok g) :
    g.source i = f.source i := by
  cases v with
  | source j =>
    simp only [Frame.write] at h
    split at h
    · contradiction
    · cases h
      exact update_other _ _ (fun eq => outside (congrArg Var.source eq.symm))
  | yul n =>
    simp only [Frame.write] at h
    repeat' split at h
    all_goals first | contradiction | cases h; rfl

private theorem writeMany_other {env : Functions} {f g : Frame} {d : Bool} {vs : List Var}
    {ws : List Word} {i : Nat} {ctx : String} (out : Var.source i ∉ vs)
    (h : f.writeMany env d ctx vs ws = .ok g) : g.source i = f.source i := by
  unfold Frame.writeMany at h
  split at h
  · contradiction
  · have go (pairs : List (Var × Word)) (a b : Frame)
        (absent : ∀ p ∈ pairs, p.1 ≠ .source i)
        (ok : Frame.writeMany.go env d a pairs = .ok b) : b.source i = a.source i := by
      induction pairs generalizing a with
      | nil => cases ok; rfl
      | cons p tail ih =>
        obtain ⟨v, w⟩ := p
        simp only [Frame.writeMany.go] at ok
        split at ok
        · contradiction
        · cases hw : a.write env d v w with
          | error => simp [hw, Except.bind] at ok
          | ok c =>
            exact (ih c (fun p hp => absent p (.tail _ hp)) (by simpa [hw, Except.bind] using ok)).trans
              (write_other (absent _ (.head _)) hw)
    exact go _ _ _ (fun p hp eq => out (eq ▸ List.of_mem_zip hp).1) h

private theorem write_result (env : Functions) (f : Frame) (d : Bool) (vs : List Var) (v : Values)
    (i : Nat) (out : vs.contains (.source i) = false) :
    (writeValues env f d vs v).Ensures i (Agrees i f) := by
  apply checked_result
  intro g hg
  exact writeMany_other (f := { f with state := v.2 }) (by simpa using out) hg

private theorem scope_result {i : Nat} {b : Block} {env : Functions} {f : Frame}
    {k : Functions → Plan Control} (hk : ∀ e, (k e).Ensures i (Agrees i f)) :
    (withScope b env f k).Ensures i (Agrees i f) := by
  apply checked_result
  intro e _
  apply bind_result (hk e)
  intro v hv
  exact hv

private theorem test_result (i : Nat) (env : Functions) (cond : Expr) (post body : Block)
    (f : Frame) (hb : body.mayWrite i = false) (hp : post.mayWrite i = false) :
    (loopTest env cond post body f).Ensures i (Agrees i f) := by
  apply bind_any
  intro v
  apply one_result
  intro w s
  dsimp only
  split
  · rfl
  · exact fun _ h => h hb hp

private theorem weaken {i : Nat} {p : Plan α} {P Q : α → Prop}
    (hp : p.Ensures i P) (h : ∀ v, P v → Q v) : p.Ensures i Q := by
  induction p with
  | ok => exact h _ hp
  | halt | refused => trivial
  | call _ _ ih => exact fun v => ih v (hp v)
  | loop _ _ ih => exact fun v hv => ih v (hp v hv)

mutual
  private theorem stmt_result (i : Nat) (st : Stmt) (env : Functions) (f : Frame)
      (out : st.mayWrite i = false) : (st.eval env f).Ensures i (Agrees i f) := by
    cases st with
    | block b => exact scope_result fun e => seq_result i b e f out
    | let_ vs init =>
      cases init with
      | none => exact write_result _ _ _ _ _ _ out
      | some e => exact bind_any _ _ fun _ => write_result _ _ _ _ _ _ out
    | assign => exact bind_any _ _ fun _ => write_result _ _ _ _ _ _ out
    | expr =>
      apply bind_any
      intro (ws, s)
      dsimp only
      split <;> first | rfl | trivial
    | if_ cond b =>
      apply bind_any
      intro v
      apply one_result
      intro w s
      dsimp only
      split
      · rfl
      · exact scope_result fun e => seq_result i b e { f with state := s } out
    | switch e cs =>
      apply bind_any
      intro v
      exact one_result fun w s => checked_result fun _ _ =>
        cases_result i cs env { f with state := s } w out
    | for_ init cond post body =>
      simp only [Stmt.mayWrite, Bool.or_eq_false_iff] at out
      rw [Stmt.eval.eq_8]
      split
      · trivial
      apply scope_result
      intro e
      apply bind_result (seq_result i init e f out.1.1)
      intro (m, g) hg
      cases m with
      | regular => exact weaken (test_result i e cond post body g out.2 out.1.2) fun _ h => h.trans hg
      | leave => exact hg
      | break_ | continue_ => trivial
    | function | leave | break_ | continue_ => rfl

  private theorem seq_result (i : Nat) (b : Block) (env : Functions) (f : Frame)
      (out : b.mayWrite i = false) : (b.seq env f).Ensures i (Agrees i f) := by
    cases b with
    | nil => rfl
    | cons st tail =>
      obtain ⟨hs, ht⟩ := Bool.or_eq_false_iff.mp out
      apply bind_result (stmt_result i st env f hs)
      intro (m, g) hg
      cases m with
      | regular => exact weaken (seq_result i tail env g ht) fun _ h => h.trans hg
      | leave | break_ | continue_ => exact hg

  private theorem cases_result (i : Nat) (cs : Cases) (env : Functions) (f : Frame) (w : Word)
      (out : cs.mayWrite i = false) : (cs.eval env f w).Ensures i (Agrees i f) := by
    cases cs with
    | nil => rfl
    | default_ b => exact scope_result fun e => seq_result i b e f out
    | cons l b rest =>
      obtain ⟨hb, hr⟩ := Bool.or_eq_false_iff.mp out
      apply checked_result
      intro v _
      split
      · exact scope_result fun e => seq_result i b e f hb
      · exact cases_result i rest env f w hr
end

private theorem iteration_result (i : Nat) (it : Iteration) :
    it.eval.Ensures i (it.preserves i) := by
  by_cases hb : it.body.mayWrite i = false
  · by_cases hp : it.post.mayWrite i = false
    · apply bind_result (scope_result fun env => seq_result i it.body env it.frame hb)
      intro (m, g) hg
      cases m with
      | leave | break_ => exact fun _ _ => hg
      | regular | continue_ =>
        apply bind_result (scope_result fun env => seq_result i it.post env g hp)
        intro (mode, f) hf
        cases mode with
        | regular => exact weaken (test_result i it.env it.cond it.post it.body f hb hp)
                        fun _ h _ _ => h.trans (hf.trans hg)
        | leave => exact fun _ _ => hf.trans hg
        | break_ | continue_ => trivial
    · exact any_result _ _ (fun _ _ h => False.elim (hp h))
  · exact any_result _ _ (fun _ h => False.elim (hb h))

private theorem finish_result (n i : Nat) (p : Plan Control) (word : Option Word)
    (h : p.Ensures i (fun v => v.2.source i = word)) {src : Source} {s : State}
    (done : p.finish n = .done src s) : src i = word := by
  induction n generalizing p with
  | zero =>
    cases p with
    | ok v => obtain ⟨m, g⟩ := v; cases m <;> simp_all [Plan.Ensures]
    | halt | refused | call | loop => simp at done
  | succ n ih =>
    cases p with
    | ok v => obtain ⟨m, g⟩ := v; cases m <;> simp_all [Plan.Ensures]
    | halt | refused => simp at done
    | call inv k => exact ih _ (bind_any _ _ h) done
    | loop it k => exact ih _ (bind_result (iteration_result i it) h) done

theorem Block.run_source_eq {b : Block} {n i : Nat} {src dst : Source} {s t : State}
    (out : b.mayWrite i = false) (done : b.run n src s = .done dst t) : dst i = src i :=
  finish_result n i _ _ (scope_result fun e => seq_result i b e _ out) done

end Solcore.Evm.Yul
