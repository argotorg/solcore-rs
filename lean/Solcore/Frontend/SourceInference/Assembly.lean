import Solcore.Frontend.SourceInference.AssemblyCaptures
import Solcore.Frontend.SourceInference.Types
import Solcore.Frontend.WordLiteral
import Solcore.Syntax.Lexer.Scan

/-! Resolve the lexical scopes of parsed assembly and constrain its enclosing source cells. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.NativeAssembly

open Evm.Yul TypeSystem

private abbrev Check := Except Error

private def bad {α : Type} (message : String) : Check α :=
  throw (.unsupportedStatement ("assembly: " ++ message))

private structure Scope where
  values : List String := []
  functions : List (String × Nat × Nat) := []
  inFunction : Bool := false

private def names (ids : List Syntax.YulIdentifier) := ids.map (·.value)

private def variableRef (scope : Scope) (state : State) (name : String) : Check Var := do
  if scope.values.contains name then return .yul name
  if !scope.inFunction then
    if let some binder := state.lookupBinder? name then return .source binder.id.binderIndex
  bad s!"SC0211 unknown Yul name {name}"

private def number (value : Syntax.CoreLiteralValue) : Check Literal := do
  let some n := numericLiteralValue? value | bad "invalid numeric literal"
  if h : n < Core.wordModulus then return .word ⟨n, h⟩
  bad "integer exceeds 256 bits"

/-- Decode a written Yul literal with the same word and string representation as execution. -/
def literal (l : Syntax.YulLiteral) : Check Literal :=
  match l.value with
  | .decimal s => number (.decimal s)
  | .hexadecimal s => number (.hexadecimal s)
  | .boolean b => pure (.word (.ofNatModulo (if b then 1 else 0)))
  | .string s => do
    let '"' :: rest := s.toList | bad "invalid string literal"
    let .closed _ _ decoded [] := Syntax.Lexer.scanQuotedString 0 rest | bad "invalid string literal"
    return .string decoded

private inductive Shape where
  | words (arity : Nat)
  | string
  | halt
  deriving DecidableEq

private def reserved (n : String) : Bool :=
  (Evm.Opcode.ofName? n).isSome || ["datacopy", "loadimmutable", "setimmutable", "linkersymbol"].contains n

private def declareFunctions (scope : Scope) (ss : List Syntax.YulStmt) : Check Scope := do
  let mut inner := scope
  for s in ss do
    if let .functionDef name params rets _ := s.value then
      if reserved name.value then bad s!"SC0245 reserved Yul function {name.value}"
      let count := (rets.map (·.value.names.toList.length)).getD 0
      inner := {inner with functions := (name.value, params.elements.length, count) :: inner.functions}
  return inner

private def call (scope : Scope) (name : String) : Check (Callee × List Shape × Shape) := do
  if let some (_, n, r) := scope.functions.find? (·.1 == name) then
    return (.function name, List.replicate n (.words 1), .words r)
  let some op := Evm.Opcode.ofName? name | do
    if reserved name then bad s!"unavailable Yul operation {name}"
    else bad s!"SC0211 unknown Yul function {name}"
  let inputs := match op with
    | .datasize | .dataoffset => [.string]
    | _ => List.replicate op.arity (.words 1)
  let result := match op with
    | .stop | .invalid | .selfdestruct | .«return» | .revert => Shape.halt
    | _ => Shape.words (if op.returnsWord then 1 else 0)
  return (.opcode op, inputs, result)

private def expression (scope : Scope) (state : State) : Nat → Syntax.YulExpr → Check (Evm.Yul.Expr × Shape)
  | 0, _ => throw .nestingLimit
  | fuel + 1, e => do
    match e.value with
    | .identifier n => return (.var (← variableRef scope state n.value), .words 1)
    | .literal l =>
      let v ← literal l
      return (.lit v, match v with | .string _ => .string | .word _ => .words 1)
    | .call n args =>
      let (callee, inputs, result) ← call scope n.value
      let actual ← args.elements.mapM (expression scope state fuel)
      unless inputs.length == actual.length do bad s!"wrong arity of {n.value}"
      for (expected, (_, ty)) in inputs.zip actual do
        unless ty == .halt || expected == ty do bad s!"wrong argument type of {n.value}"
      return (.call callee (.ofList (actual.map Prod.fst)), result)
    | .error => bad "invalid expression"

private def checkArity (n : Nat) (shape : Shape) : Check Unit := do
  let count := match shape with | .words k => k | .string | .halt => 1
  unless n == count do bad "wrong number of assignment targets"

mutual
  private def block (state : State) : Nat → Scope → List Syntax.YulStmt → Check (Block × Scope × Shape)
    | 0, _, _ => throw .nestingLimit
    | fuel + 1, scope, ss => do
      let scope ← declareFunctions scope ss
      let (stmts, scope, result) ← ss.foldlM (init := ([], scope, Shape.words 0)) fun (rev, current, _) s => do
        let (stmt, after, result) ← statement state fuel current s
        return (stmt :: rev, after, result)
      return (.ofList stmts.reverse, scope, result)

  private def statement (state : State) : Nat → Scope → Syntax.YulStmt → Check (Stmt × Scope × Shape)
    | 0, _, _ => throw .nestingLimit
    | fuel + 1, scope, s => do
      let expr := expression scope state fuel
      let body := fun ss => Prod.fst <$> block state fuel scope ss
      match s.value with
      | .block ss => return (.block (← body ss), scope, .words 0)
      | .letDecl ids init =>
        let ns := names ids.toList
        let v ← init.mapM expr
        if let some (_, shape) := v then checkArity ns.length shape
        return (.let_ (ns.map Var.yul) (v.map Prod.fst), {scope with values := ns ++ scope.values}, .words 0)
      | .assign ids val =>
        let (v, shape) ← expr val
        checkArity ids.toList.length shape
        let targets ← (names ids.toList).mapM (variableRef scope state)
        return (.assign targets v, scope, .words 0)
      | .expression e =>
        let (v, shape) ← expr e
        return (.expr v, scope, shape)
      | .ifThen cond ss => return (.if_ (← expr cond).1 (← body ss), scope, .words 0)
      | .switch e cases defaultBody =>
        let v ← expr e
        let cs ← cases.toList.mapM fun c => do
          let .arm l ss := c.value
          return (← literal l, ← body ss)
        let tail ← match defaultBody with
          | none => pure Cases.nil
          | some ss => Cases.default_ <$> body ss
        return (.switch v.1 (cs.foldr (fun (l, b) rest => .cons l b rest) tail), scope, .words 0)
      | .forLoop init cond post ss =>
        let (i, loopScope, _) ← block state fuel scope init
        let c ← expression loopScope state fuel cond
        let (p, _, _) ← block state fuel loopScope post
        let (b, _, _) ← block state fuel loopScope ss
        return (.for_ i c.1 p b, scope, .words 0)
      | .functionDef n params rets ss =>
        let ps := names params.elements
        let rs := names ((rets.map (·.value.names.toList)).getD [])
        let (b, _, _) ← block state fuel {scope with values := ps ++ rs, inFunction := true} ss
        return (.function n.value ps rs b, scope, .words 0)
      | .leave => return (.leave, scope, .words 0)
      | .break => return (.break_, scope, .words 0)
      | .continue => return (.continue_, scope, .words 0)
      | .error => bad "invalid statement"
end

/-- Resolve the block with the current lexical binders. A read and a write impose the
same word constraint on the same source local. -/
def infer (fuel : Nat) (ss : List Syntax.YulStmt) (state : State) : Check (StatementForm × Ty × State) := do
  let (b, _, result) ← block state fuel {} ss
  let mut after := state
  let used := AssemblyCaptures.referenced b
  for i in used do
    let some binder := state.localBinders.find? (·.id.binderIndex == i) | bad s!"out of scope: {i}"
    match Detail.unify after binder.scheme.body .word with
    | .ok unified => after := unified
    | .error _ => bad s!"SC0204 non-word capture {binder.name}"
  -- Retain only possible word captures up to the last use, including flexible
  -- locals whose type will be settled outside this block.
  let candidates := state.localBinders.filterMap fun binder => do
    let last ← used.getLast?
    guard (binder.id.binderIndex ≤ last)
    match after.resolve binder.scheme.body with
    | .variable _ => pure binder.id.binderIndex
    | ty => if ty == .word then pure binder.id.binderIndex else none
  let form ← (AssemblyCaptures.provisional state.owner candidates.mergeSort b).mapError Error.unsupportedStatement
  let (type, finalState) := match result with
    | .words n => (Ty.productMany (List.replicate n Ty.word), after)
    | .string => (Ty.string, after)
    | .halt => after.fresh
  return (form, type, finalState)

end Solcore.Frontend.SourceInference.NativeAssembly
