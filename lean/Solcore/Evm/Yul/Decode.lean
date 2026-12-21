import Lean.Data.Json
import Solcore.Evm.Yul.Syntax

/-! Decode the Rust compiler's assembly body array. Paths refer to positions in that array. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Lean (Json)
open Solcore.Core (Word wordModulus)

namespace Decode

structure Node where
  json : Json
  path : String

abbrev D := Except String

def Node.fail {α : Type} (n : Node) (message : String) : D α :=
  .error s!"{n.path}: {message}"

def Node.get {α : Type} (n : Node) (read : Json → D α) : D α :=
  (read n.json).mapError fun e => s!"{n.path}: {e}"

def Node.field (n : Node) (key : String) : D Node := do
  let path := n.path ++ "." ++ key
  let j ← (n.json.getObjVal? key).mapError fun e => s!"{path}: {e}"
  return ⟨j, path⟩

def Node.has (n : Node) (key : String) : Bool := (n.json.getObjVal? key).isOk

def Node.text (n : Node) (key : String) : D String := do
  (← n.field key).get Json.getStr?

def Node.items {α : Type} (n : Node) (read : Node → D α) : D (List α) := do
  let a ← n.get Json.getArr?
  a.toList.zipIdx.mapM fun (j, i) => read ⟨j, s!"{n.path}[{i}]"⟩

def binder (parameters : Nat) (n : Node) (key : String) : D Var := do
  let _ ← n.text "name"
  let idx ← n.field key
  let i ← idx.get Json.getNat?
  if key == "local" then return .source (parameters + i)
  if i < parameters then return .source i
  idx.fail s!"parameter {i} outside {parameters} parameters"

def name (parameters : Nat) (n : Node) : D Var := do
  match ["local", "index", "yul"].filter n.has with
  | ["yul"] => return .yul (← n.text "yul")
  | [key] => binder parameters n key
  | _ => n.fail "expected one of local, index, yul"

def literal (kind : String) (n : Node) : D Literal := do
  match kind with
  | "lit" =>
    let i ← n.field "int"
    let s ← i.get Json.getStr?
    let some v := s.toNat? | i.fail "expected decimal digits"
    if h : v < wordModulus then return .word ⟨v, h⟩
    i.fail "integer exceeds 256 bits"
  | "str" => return .string (← n.text "value")
  | "bool" => return .word (if ← (← n.field "value").get Json.getBool? then
      Word.ofNatModulo 1 else Word.zero)
  | _ => (← n.field "k").fail s!"unknown literal kind {kind}"

def callee (n : Node) : D Callee := do
  match n.has "opcode", n.has "function" with
  | true, false =>
    let op ← n.text "opcode"
    let some code := Opcode.ofName? op | (← n.field "opcode").fail s!"unknown opcode {op}"
    return .opcode code
  | false, true => return .function (← n.text "function")
  | _, _ => n.fail "expected one of opcode, function"

def expr (parameters : Nat) : Nat → Node → D Expr
  | 0, n => n.fail "expression nesting exceeds input size"
  | depth + 1, n => do
    let k ← n.text "k"
    match k with
    | "lit" | "str" | "bool" => return .lit (← literal k n)
    | "local" => return .var (← binder parameters n "local")
    | "param" => return .var (← binder parameters n "index")
    | "yul" => return .var (.yul (← n.text "yul"))
    | "call" =>
      return .call (← callee (← n.field "name"))
        (.ofList (← (← n.field "args").items (expr parameters depth)))
    | _ => (← n.field "k").fail s!"unknown expression kind {k}"

def stmt (parameters : Nat) : Nat → Node → D Stmt
  | 0, n => n.fail "statement nesting exceeds input size"
  | depth + 1, n => do
    let block := fun (a : Node) => Block.ofList <$> a.items (stmt parameters depth)
    let body := fun key => (n.field key).bind block
    let e := fun key => (n.field key).bind (expr parameters depth)
    let names := fun key => (n.field key).bind (·.items (name parameters))
    let strings := fun key => (n.field key).bind (·.items (·.get Json.getStr?))
    let k ← n.text "k"
    match k with
    | "block" => return .block (← body "body")
    | "let" => return .let_ (← names "names") (← if n.has "init" then some <$> e "init" else pure none)
    | "assign" => return .assign (← names "names") (← e "value")
    | "expr" => return .expr (← e "e")
    | "if" => return .if_ (← e "cond") (← body "body")
    | "for" => return .for_ (← body "init") (← e "cond") (← body "post") (← body "body")
    | "switch" =>
      let v ← e "value"
      let cases ← (← n.field "cases").items fun c => do
        let l ← c.field "lit"
        return (← literal (← l.text "k") l, ← block (← c.field "body"))
      let last ← if n.has "default" then Cases.default_ <$> body "default" else pure .nil
      return .switch v (cases.foldr (fun (l, b) tail => .cons l b tail) last)
    | "function" =>
      return .function (← n.text "name") (← strings "params") (← strings "rets")
        (← body "body")
    | "leave" => return .leave
    | "break" => return .break_
    | "continue" => return .continue_
    | _ => (← n.field "k").fail s!"unknown statement kind {k}"

/- An executable nesting bound obtained directly from the input tree. -/
mutual
  def depth : Json → Nat
    | .arr ⟨xs⟩ => 1 + arrayDepth xs
    | .obj ⟨⟨tree⟩⟩ => 1 + objectDepth tree
    | _ => 1

  def arrayDepth : List Json → Nat
    | [] => 0
    | j :: js => max (depth j) (arrayDepth js)

  def objectDepth : Std.DTreeMap.Internal.Impl String (fun _ => Json) → Nat
    | .leaf => 0
    | .inner _ _ j l r => max (depth j) (max (objectDepth l) (objectDepth r))
end

end Decode

def Block.ofJson? (parameters : Nat) (json : Json) : Except String Block :=
  Block.ofList <$> (Decode.Node.mk json "body").items (Decode.stmt parameters (Decode.depth json))

end Solcore.Evm.Yul
