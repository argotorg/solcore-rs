import Lean

/-!
# Prepared bodies: the registry

`solcore_prepare … as A` adds a body's facts as constants under `A` and records a `Prepared`
entry here: the rules a run of the body needs, each a `Rule` naming those constants. `solcore_run`
and `solcore_step` turn the rules into `simp` arguments (`Run.lean`); `solcore_loop` and the entry
commands (`Project/Entry/Prepare.lean`) read them to find a body's loops and calls.
-/

namespace Solcore.Prove.Tactic
open Lean

/-- One `simp` argument of a body's run, its facts of type `α`: generated constants (`Rule`) for
a prepared body, proof terms for `solcore_trace`. -/
inductive RuleOf (α : Type) where
  /-- A fact, used as it is (a lookup, a context, a static check, a selection). -/
  | fact (fact : α)
  /-- `lemma f₁ … fₙ`: an evaluator lemma applied to facts. -/
  | apply (lemma : Name) (facts : Array α)
  /-- `evalStatementForm_match (resolution := resolution) scrutinee`: a match statement at its
  resolution and its scrutinee's lookup. -/
  | matchWith (resolution scrutinee : α)
  /-- `evalForm_indirectCall _ noCoercions arity`: an indirect call, its callee left to `simp`. -/
  | indirectCall (noCoercions arity : α)
  deriving Inhabited, Repr, BEq

/-- A prepared body's rule: its facts are the constants `solcore_prepare` added. -/
abbrev Rule := RuleOf Name

/-- A prepared body: its namespace `A` (whose `A.body` is the body), the rules of its run,
whether it is a function's body (run from `applyFunction` by `A.instance_eq`), and the base
program it was prepared against. -/
structure Prepared where
  body : Name
  rules : Array Rule
  function : Bool
  base : Name

initialize prepared : SimplePersistentEnvExtension Prepared (NameMap Prepared) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.body e
    addImportedFn := fun modules => modules.foldl (fun m entries =>
      entries.foldl (fun m e => m.insert e.body e) m) {} }

end Solcore.Prove.Tactic
