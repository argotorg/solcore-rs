import Solcore.Frontend.SourceInference.TypedIR
import Solcore.Frontend.SourceInference.AssemblyNames

/-! Translate source-binder indices to positions in an assembly statement's capture list. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.AssemblyCaptures

open Solcore.Evm.Yul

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

def referenced (block : Block) : List Nat :=
  let remember (i : Nat) : StateM (Std.TreeSet Nat) Nat := do
    modify (·.insert i)
    return i
  ((blockM remember block).run {}).2.toList

/-- Preserve the decoded block when its source indices fit an in-scope word prefix.
If there is a gap that cannot be listed, translate references to their positions among
the captured cells. Both lists follow the decoder's parameter-then-local order. -/
private def select (types : Std.HashMap Nat TypeSystem.Ty)
    (block : Block) (profile : SourceProfile) (sourceNames : List String := []) : Except String (List Nat × Block) := do
  let block ← if profile == .fullSource then AssemblyNames.resolve block sourceNames else pure block
  let indices := referenced block
  let count := (indices.getLast?.map (· + 1)).getD 0
  if count ≤ types.size then
    let positions := List.range count
    if positions.all (fun i => types[i]? == some TypeSystem.Ty.word) then
      return (positions, block)
  let locals ← indices.mapM fun i => do
    match types[i]? with
    | none => throw s!"assembly: source binder {i} is out of scope"
    | some ty =>
      unless ty = TypeSystem.Ty.word do
        throw s!"assembly: source binder {i} must have type word (has {reprStr ty})"
      return i
  return (locals, ← blockM (m := Except String) (fun i => pure (indices.idxOf i)) block)

/-- Construct the statement from the parameter-then-local indices of a SAIL document. -/
def statement (owner : Resolved.DeclarationId) (types : Std.HashMap Nat TypeSystem.Ty)
    (block : Block) (profile : SourceProfile := .compiler) (sourceNames : List String := []) :
    Except String StatementForm := do
  let (indices, block) ← select types block profile sourceNames
  return .assembly (indices.map fun i => ⟨owner, i⟩) block

/-- Remember the lexical candidates until later assignments settle their types and all
source binder identities are known. Each reference already names its actual source cell. -/
def provisional (owner : Resolved.DeclarationId) (indices : List Nat) (block : Block) :
    Except String StatementForm := do
  let b ← blockM (m := Except String) (fun i => do
    let some pos := indices.idxOf? i | throw s!"assembly: missing enclosing binder {i}"
    return pos) block
  return .assembly (indices.map fun i => ⟨owner, i⟩) b

/-- The native checker reserves hidden match binders between written declarations.
Use the ordinals of written declarations to select the same prefix as the reader, then
put the actual native cell identities into the statement. Closed scopes leave gaps. -/
def finalize (declarations : Std.HashMap Nat (Nat × TypeSystem.Ty))
    (locals : List Resolved.LocalId) (block : Block) (profile : SourceProfile := .compiler) :
    Except String StatementForm := do
  let entries ← locals.mapM fun id => do
    let some entry := declarations[id.binderIndex]? | throw s!"assembly: missing declaration {id.binderIndex}"
    return entry
  let raw ← blockM (m := Except String) (fun i => do
    let some (ordinal, _) := entries[i]? | throw "assembly: invalid capture position"
    return ordinal) block
  let (indices, b) ← select (Std.HashMap.ofList entries) raw profile
  let cells := Std.HashMap.ofList ((entries.map Prod.fst).zip locals)
  let captures ← indices.mapM fun i => do
    let some cell := cells[i]? | throw s!"assembly: missing lexical binder {i}"
    return cell
  return .assembly captures b

end Solcore.Frontend.SourceInference.AssemblyCaptures
