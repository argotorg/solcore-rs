import Solcore.Prove.Load.Basic
import Solcore.Evm.Yul.Decode

/-! Source binders in a decoded Yul block and their positions in the assembly statement. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Solcore.Evm.Yul

namespace Assembly

private def varM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Var → m Var
  | .source i => Var.source <$> f i
  | .yul name => pure (.yul name)

mutual
  private def exprM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Expr → m Expr
    | .lit l => pure (.lit l)
    | .var v => Expr.var <$> varM f v
    | .call c args => Expr.call c <$> argsM f args

  private def argsM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Args → m Args
    | .nil => pure .nil
    | .cons e es => return .cons (← exprM f e) (← argsM f es)
end

mutual
  private def stmtM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Stmt → m Stmt
    | .block b => Stmt.block <$> blockM f b
    | .let_ vs e => return .let_ (← vs.mapM (varM f)) (← e.mapM (exprM f))
    | .assign vs e => return .assign (← vs.mapM (varM f)) (← exprM f e)
    | .expr e => Stmt.expr <$> exprM f e
    | .if_ e b => return .if_ (← exprM f e) (← blockM f b)
    | .switch e cs => return .switch (← exprM f e) (← casesM f cs)
    | .for_ i e p b => return .for_ (← blockM f i) (← exprM f e) (← blockM f p) (← blockM f b)
    | .function n ps rs b => Stmt.function n ps rs <$> blockM f b
    | .leave => pure .leave
    | .break_ => pure .break_
    | .continue_ => pure .continue_

  private def blockM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Block → m Block
    | .nil => pure .nil
    | .cons s ss => return .cons (← stmtM f s) (← blockM f ss)

  private def casesM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Cases → m Cases
    | .nil => pure .nil
    | .default_ b => Cases.default_ <$> blockM f b
    | .cons l b cs => return .cons l (← blockM f b) (← casesM f cs)
end

/-- Preserve the decoded block when its source indices fit an in-scope word prefix.
If there is a gap that cannot be listed, translate references to their positions among
the captured cells. Both lists follow the decoder's parameter-then-local order. -/
def statement (owner : Resolved.DeclarationId) (types : Std.HashMap Nat TypeSystem.Ty)
    (parameters : Nat) (json : Lean.Json) : D Frontend.SourceInference.StatementForm := do
  let block ← (Block.ofJson? parameters json).mapError fun message => .form s!"assembly: {message}"
  let remember (i : Nat) : StateM (Std.TreeSet Nat) Nat := do
    modify (·.insert i)
    return i
  let indices := ((blockM remember block).run {}).2.toList
  let count := (indices.getLast?.map (· + 1)).getD 0
  if count ≤ types.size then
    let positions := List.range count
    if positions.all (fun i => types[i]? == some TypeSystem.Ty.word) then
      return .assembly (positions.map (fun i => ⟨owner, i⟩)) block
  let locals ← indices.mapM fun i => do
    match types[i]? with
    | none => refuse s!"assembly: source binder {i} is out of scope"
    | some ty =>
      unless ty = TypeSystem.Ty.word do
        refuse s!"assembly: source binder {i} must have type word (has {reprStr ty})"
      return { owner, binderIndex := i : Resolved.LocalId }
  return .assembly locals (← blockM (m := D) (fun i => pure (indices.idxOf i)) block)

end Assembly
end Solcore.Prove.Load
