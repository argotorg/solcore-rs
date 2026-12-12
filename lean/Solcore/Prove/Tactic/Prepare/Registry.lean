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

/-- One `simp` argument of a prepared body's run. -/
inductive Rule where
  /-- A generated fact, used as it is (a lookup, a context, a static check, a selection). -/
  | fact (name : Name)
  /-- `lemma f₁ … fₙ`: an evaluator lemma applied to generated facts. -/
  | apply (lemma : Name) (facts : Array Name)
  /-- `evalStatementForm_match (resolution := resolution) scrutinee`: a match statement at its
  resolution's constant and its scrutinee's lookup. -/
  | matchWith (resolution scrutinee : Name)
  /-- `evalForm_indirectCall _ noCoercions arity`: an indirect call, its callee left to `simp`. -/
  | indirectCall (noCoercions arity : Name)
  deriving Inhabited, Repr, BEq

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
