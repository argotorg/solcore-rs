import Solcore.Evm.Yul.Environment

/-! Resolve lexical Yul bindings after the producer has identified source captures. -/

namespace Solcore.Frontend.SourceInference.AssemblyNames

open Evm.Yul

private abbrev Bindings := List (String × String)

private inductive LoopRegion where
  | outside | initializer | body
  deriving BEq

private structure Scope where
  loop : LoopRegion := .outside
  inFunction : Bool := false
  sourceNames : List String := []
  variables : Bindings := []
  functions : Bindings := []

private abbrev Rename := StateT (Std.HashMap String Nat) (Except String)

/-- Reserve separate spellings for generated names and arbitrary names read from JSON. -/
private def original (name : String) : String :=
  if name.startsWith "#" then "#source:" ++ name else name

private def fresh (name : String) : Rename String := do
  let count := (← get)[name]?.getD 0
  modify (·.insert name (count + 1))
  return if count == 0 then original name else s!"#binding:{count}:{name}"

private def atName (bindings : Bindings) (name : String) : String :=
  (bindings.lookup name).getD (original name)

private def resolveVar (scope : Scope) : Var → Var
  | .source i => .source i
  | .yul n => .yul (atName scope.variables n)

mutual
  private def expr (s : Scope) : Expr → Expr
    | .lit l => .lit l
    | .var v => .var (resolveVar s v)
    | .call (.opcode op) args => .call (.opcode op) (operands s args)
    | .call (.function n) args => .call (.function (atName s.functions n)) (operands s args)
  private def operands (s : Scope) : Args → Args
    | .nil => .nil
    | .cons e es => .cons (expr s e) (operands s es)
end

private def bindVariables (s : Scope) (ns : List String) : Rename Scope := do
  unless ns.Nodup do throw "SC0124: duplicate name in Yul binding list"
  let mut vars := s.variables
  for n in ns do
    if (s.functions.lookup n).isSome then throw s!"SC0125: variable and Yul function share the name '{n}'"
    vars := (n, ← fresh n) :: vars
  return {s with variables := vars}

private def functionNames : Block → List String
  | .nil => []
  | .cons (.function n ..) ss => n :: functionNames ss
  | .cons _ ss => functionNames ss

private def hoist (s : Scope) (b : Block) : Rename Scope := do
  let ns := functionNames b
  unless ns.Nodup do throw "SC0432: duplicate Yul function in the same block"
  let mut fs := s.functions
  for n in ns do
    if s.sourceNames.contains n || (s.variables.lookup n).isSome then throw s!"SC0125: variable and Yul function share the name '{n}'"
    fs := (n, ← fresh n) :: fs
  return {s with functions := fs}

private def followedBy (last : Stmt) : Block → Block
  | .nil => .cons last .nil
  | .cons head tail => .cons head (followedBy last tail)

mutual
  private def sequence (s : Scope) : Block → Rename (Block × Scope)
    | .nil => return (.nil, s)
    | .cons first rest => do
      let (head, next) ← statement s first
      let (tail, finalScope) ← sequence next rest
      return (.cons head tail, finalScope)

  private def statement (s : Scope) : Stmt → Rename (Stmt × Scope)
    | .block b => do return (.block (← nested s b), s)
    | .let_ ns init => do
      let after ← bindVariables s (ns.filterMap fun v => match v with | .yul n => some n | _ => none)
      return (.let_ (ns.map (resolveVar after)) (init.map (expr s)), after)
    | .assign ns e => return (.assign (ns.map (resolveVar s)) (expr s e), s)
    | .expr e => return (.expr (expr s e), s)
    | .if_ e b => do return (.if_ (expr s e) (← nested s b), s)
    | .switch e cs => do return (.switch (expr s e) (← cases s cs), s)
    | .for_ i e p b => do
      let (init, loopScope) ← sequence (← hoist {s with loop := .initializer} i) i
      let cond := expr loopScope e
      let post ← nested {loopScope with loop := .outside} p
      let body ← nested {loopScope with loop := .body} b
      -- A function in a nested loop's body or post belongs to that nested scope.
      -- Run the initializer in the surrounding lexical block when the evaluator's
      -- recursive initializer guard would otherwise reach this inner function.
      if init.hasFunction then
        return (.block (followedBy (.for_ .nil cond post body) init), s)
      return (.for_ init cond post body, s)
    | .function n ps rs b => do
      if s.loop == .initializer then throw "SC0253: cannot define a Yul function in a for-loop initializer"
      let inner ← bindVariables {functions := s.functions, inFunction := true} (ps ++ rs)
      return (.function (atName s.functions n) (ps.map (atName inner.variables))
        (rs.map (atName inner.variables)) (← nested inner b), s)
    | .leave => do
      unless s.inFunction do throw "SC0251: leave requires a Yul function"
      return (.leave, s)
    | .break_ => do
      unless s.loop == .body do throw "SC0251: break requires a Yul for-loop body"
      return (.break_, s)
    | .continue_ => do
      unless s.loop == .body do throw "SC0251: continue requires a Yul for-loop body"
      return (.continue_, s)

  private def nested (s : Scope) (b : Block) : Rename Block := do
    return (← sequence (← hoist s b) b).1

  private def cases (s : Scope) : Cases → Rename Cases
    | .nil => return .nil
    | .default_ b => return .default_ (← nested s b)
    | .cons lit b cs => return .cons lit (← nested s b) (← cases s cs)
end

/-- Source binders already have identities. Yul uses resolve against the written
scope, and distinct declarations receive distinct names throughout the assembly. -/
def resolve (b : Block) (sourceNames : List String := []) : Except String Block :=
  (nested {sourceNames} b).run' {}

end Solcore.Frontend.SourceInference.AssemblyNames
