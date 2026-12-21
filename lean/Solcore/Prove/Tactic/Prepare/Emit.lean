import Solcore.Prove.Tactic.Helpers
import Solcore.Prove.Tactic.Extension

/-!
# Prepared bodies: emitting data and facts

Every constant `solcore_prepare` adds goes through `dataDef` (a definition: a context, an
instantiation, a body) or `fact` (a theorem `lhs = rhs`, proved by `rfl` unless a witness is
given). A body is prepared at `base.extend tail` for a fresh variable `tail`, so its static checks
reduce over the loaded prefix `base`. A constant whose value mentions that program is stated over
every program `p` (a fact: with `base.Extends p`, through `overExtensions`); one that inspects
`tail` itself is refused, as it would not hold at every extension.
-/

namespace Solcore.Prove.Tactic.Prepare
open Lean Meta
open SourceSemantics

/-- The program a body is prepared at: `program = base.extend tail`. -/
structure Family where
  base : Expr
  tail : Expr
  program : Expr

abbrev GenM := ReaderT Family MetaM

/-- `e` with the prepared program replaced by `p`; an error if `e` still reads the tail. -/
def generalizeProgram (f : Family) (e p : Expr) : MetaM Expr := do
  let value := e.replace fun x => if x == f.program then some p else none
  if value.containsFVar f.tail.fvarId! then
    throwError "static calculation inspects the extension beyond the loaded prefix"
  return value

/-- Add the definition `name := value` (over the program when `value` mentions it), reducible
when `transparent`; return the constant as the body's facts use it. -/
def dataDef (name : Name) (value : Expr) (transparent := false) : GenM Expr := do
  let f ← read
  let varies := value.containsFVar f.tail.fvarId!
  let term ← if varies then withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      mkLambdaFVars #[p] (← generalizeProgram f value p)
    else pure value
  Load.addData name (← inferType term) term
  if transparent then setReducibleAttribute name
  return if varies then mkApp (mkConst name) f.program else mkConst name

/-- Add the theorem `name : ∀ vars, lhs = rhs`, by `witness` or `rfl`. Over the program it is
stated at every `p` with `base.Extends p`. -/
def fact (name : Name) (lhs rhs : Expr) (vars : Array Expr := #[])
    (witness : Option Expr := none) : GenM Name := do
  let f ← read
  let prop ← mkForallFVars vars (← mkEq lhs rhs)
  let proof ← mkLambdaFVars vars (← witness.elim (mkEqRefl rhs) pure)
  if prop.containsFVar f.tail.fvarId! then
    withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      let motive ← mkLambdaFVars #[p] (← generalizeProgram f prop p)
      let onTail ← mkLambdaFVars #[f.tail] proof
      let lifted := mkApp3 (mkConst ``overExtensions) f.base motive onTail
      -- Give the theorem its public type, independently of the proof term.
      withLocalDeclD `extension (mkApp2 (mkConst ``Program.Extends) f.base p) fun ext => do
        let type ← mkForallFVars #[p, ext] (← generalizeProgram f prop p)
        let pf ← mkLambdaFVars #[p, ext] (mkApp2 lifted p ext)
        Load.addFact name type pf
  else
    Load.addFact name prop proof
  return name

/-- `name : lhs = some rhs`. -/
def someFact (name : Name) (lhs rhs : Expr) : GenM Name := do
  fact name lhs (← mkSome (← inferType rhs) rhs)

/-- `name : lhs = true`, a static check. -/
def boolFact (name : Name) (lhs : Expr) : GenM Name :=
  fact name lhs (mkConst ``Bool.true)

end Solcore.Prove.Tactic.Prepare
