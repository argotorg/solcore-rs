import Solcore.Evm.Yul.Eval

/-! Fuel stability and the syntactic fragment executable even at zero fuel. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

theorem Plan.finish_mono (n m : Nat) (p : Plan Control) (le : n ≤ m)
    (complete : p.finish n ≠ .outOfFuel) : p.finish m = p.finish n := by
  induction n generalizing m p with
  | zero =>
    cases p with
    | ok v => obtain ⟨mode, f⟩ := v; cases mode <;> simp
    | halt | refused => simp
    | call | loop => simp at complete
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    cases p with
    | ok v => obtain ⟨mode, f⟩ := v; cases mode <;> simp
    | halt | refused => simp
    | call | loop => apply ih _ _ (by omega) complete

theorem Block.run_mono {n m : Nat} {b : Block} {src : Source} {s : State} {r : Outcome}
    (run : b.run n src s = r) (complete : r ≠ .outOfFuel) (le : n ≤ m) :
    b.run m src s = r := by
  subst r
  exact Plan.finish_mono n m _ le complete

mutual
  def Expr.straight : Expr → Bool
    | .lit _ | .var _ => true
    | .call (.opcode _) args => args.straight
    | .call (.function _) _ => false

  def Args.straight : Args → Bool
    | .nil => true
    | .cons e es => e.straight && es.straight
end

mutual
  def Stmt.straight : Stmt → Bool
    | .block b | .function _ _ _ b => b.straight
    | .let_ _ none | .break_ | .continue_ | .leave => true
    | .let_ _ (some e) | .assign _ e | .expr e => e.straight
    | .if_ e b => e.straight && b.straight
    | .switch e cs => e.straight && cs.straight
    | .for_ .. => false

  def Block.straight : Block → Bool
    | .nil => true
    | .cons st b => st.straight && b.straight

  def Cases.straight : Cases → Bool
    | .nil => true
    | .default_ b => b.straight
    | .cons _ b cs => b.straight && cs.straight
end

variable {α β : Type}

private def Ready : Plan α → Prop
  | .call .. | .loop .. => False
  | _ => True

private theorem ready_bind {p : Plan α} {k : α → Plan β} (hp : Ready p)
    (hk : ∀ a, Ready (k a)) : Ready (p.bind k) := by
  cases p <;> first | exact hp | apply hk | trivial

private theorem ready_checked {x : Except Reason α} {k : α → Plan β} (hk : ∀ a, Ready (k a)) :
    Ready (checked x k) := by cases x <;> first | apply hk | trivial

private theorem ready_one {context : String} {p : Values} {k : Word → State → Plan α}
    (hk : ∀ w s, Ready (k w s)) : Ready (one context p k) := by
  unfold one
  split <;> first | apply hk | trivial

private theorem ready_opcode (op : Opcode) (p : Values) (env : Functions) :
    Ready (invoke env (.opcode op) p) := by
  change Ready (opcodeResult (op.run p.1 p.2))
  cases op.run p.1 p.2 <;> trivial

private theorem ready_object (callee : Callee) (label : String) (ws : List Word) (s : State) :
    Ready (invokeObject callee label ws s) := by
  cases callee with
  | opcode op =>
    change Ready (opcodeResult (op.runSymbol label ws s))
    cases op.runSymbol label ws s <;> trivial
  | function => trivial

/-- An operand list that is not a labelled builtin's is refused. -/
local macro "object_refused" : tactic =>
  `(tactic| (rw [Args.evalObject.eq_3 _ _ _ _ (by intro _ h; cases h)
    (by intro _ _ _ h; cases h)]; trivial))

mutual
  private theorem expr_ready (e : Expr) (env : Functions) (f : Frame) (h : e.straight) :
      Ready (e.eval env f) := by
    cases e with
    | lit | var => apply ready_checked; intro; trivial
    | call c es =>
      cases c with
      | function => contradiction
      | opcode op =>
        rw [Expr.eval.eq_3]
        split
        · exact object_ready es env f _ h
        · exact ready_bind (args_ready es env f h) fun _ => ready_opcode ..
  private theorem args_ready (es : Args) (env : Functions) (f : Frame) (h : es.straight) :
      Ready (es.eval env f) := by
    cases es with
    | nil => trivial
    | cons e tail =>
      obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp h
      apply ready_bind (args_ready tail env f ht)
      intro (ws, s)
      apply ready_bind (expr_ready e env _ he)
      intro
      apply ready_one
      intros
      trivial
  /-- A labelled builtin's operands are straight when its arguments are. -/
  private theorem object_ready (es : Args) (env : Functions) (f : Frame) (c : Callee)
      (h : es.straight) : Ready (es.evalObject env f c) := by
    cases es with
    | nil => object_refused
    | cons base rest =>
      cases rest with
      | nil =>
        cases base with
        | lit l => cases l with
          | string => exact ready_object ..
          | word => object_refused
        | var | call => object_refused
      | cons middle rest =>
        cases rest with
        | nil => cases middle <;> object_refused
        | cons value rest =>
          cases rest with
          | cons => cases middle <;> object_refused
          | nil =>
            cases middle with
            | var | call => object_refused
            | lit l => cases l with
              | word => object_refused
              | string label =>
                obtain ⟨hb, _, hv, _⟩ : base.straight ∧ true ∧ value.straight ∧ true := by
                  simpa [Args.straight, Expr.straight] using h
                rw [Args.evalObject.eq_2]
                apply ready_bind (expr_ready value env f hv)
                intro
                apply ready_one
                intro _ s
                apply ready_bind (expr_ready base env { f with state := s } hb)
                intro
                apply ready_one
                intros
                exact ready_object ..
end

private theorem ready_scope (b : Block) (env : Functions) (f : Frame)
    (k : Functions → Plan Control) (hk : ∀ inner, Ready (k inner)) :
    Ready (withScope b env f k) := by
  apply ready_checked
  intro inner
  apply ready_bind (hk inner)
  intro (_, g)
  trivial

private theorem ready_write (env : Functions) (f : Frame) (d : Bool) (vs : List Var) (p : Values) :
    Ready (writeValues env f d vs p) := by apply ready_checked; intro; trivial

mutual
  private theorem stmt_ready (st : Stmt) (env : Functions) (f : Frame) (h : st.straight) :
      Ready (st.eval env f) := by
    cases st with
    | block b => exact ready_scope _ _ _ _ (fun inner => seq_ready b inner f h)
    | let_ vs init =>
      cases init with
      | none => apply ready_write
      | some e => exact ready_bind (expr_ready e env f h) fun _ => ready_write ..
    | assign vs e => exact ready_bind (expr_ready e env f h) fun _ => ready_write ..
    | expr e =>
      apply ready_bind (expr_ready e env f h)
      intro (ws, s)
      dsimp only
      split <;> trivial
    | if_ e b =>
      obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.mp h
      apply ready_bind (expr_ready e env f he)
      intro
      apply ready_one
      intro w s
      dsimp only
      split
      · trivial
      · exact ready_scope _ _ _ _ (fun inner => seq_ready b inner _ hb)
    | switch e cs =>
      obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp h
      apply ready_bind (expr_ready e env f he)
      intro
      exact ready_one fun w _ => ready_checked fun _ => cases_ready cs env _ w hc
    | for_ => contradiction
    | function | leave | break_ | continue_ => trivial

  private theorem seq_ready (b : Block) (env : Functions) (f : Frame) (h : b.straight) :
      Ready (b.seq env f) := by
    cases b with
    | nil => trivial
    | cons st tl =>
      obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
      apply ready_bind (stmt_ready st env f hs)
      intro (mode, g)
      cases mode <;> first | exact seq_ready tl env g ht | trivial

  private theorem cases_ready (cs : Cases) (env : Functions) (f : Frame) (w : Word)
      (h : cs.straight) : Ready (cs.eval env f w) := by
    cases cs with
    | nil => trivial
    | default_ b => exact ready_scope _ _ _ _ (fun inner => seq_ready b inner _ h)
    | cons l b rest =>
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ready_checked
      intro
      split
      · exact ready_scope _ _ _ _ (fun inner => seq_ready b inner _ hb)
      · exact cases_ready rest env f w hr
end

theorem Block.run_ne_outOfFuel (b : Block) (h : b.straight) (n : Nat) (src : Source) (s : State) :
    b.run n src s ≠ .outOfFuel := by
  let f : Frame := { source := src, state := s }
  have ready : Ready (b.eval [] f) := ready_scope _ _ _ _ (fun env => seq_ready b env f h)
  change (b.eval [] f).finish n ≠ _
  generalize heval : b.eval [] f = p at ready ⊢
  cases p with
  | ok v => obtain ⟨mode, g⟩ := v; cases mode <;> simp
  | halt | refused => simp
  | call | loop => exact False.elim ready

theorem Block.run_straight (b : Block) (h : b.straight) (n m : Nat) (src : Source) (s : State) :
    b.run n src s = b.run m src s := by
  have stable := fun k => b.run_mono (n := 0) (m := k) rfl (b.run_ne_outOfFuel h 0 src s)
    (Nat.zero_le k)
  exact (stable n).trans (stable m).symm

end Solcore.Evm.Yul
