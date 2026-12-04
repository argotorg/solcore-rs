import Solcore.Evm.Yul
import Solcore.Test.Evm.Yul.Symbolic

/-! Compiler fixtures, scope and control flow, fuel boundaries, and decoder errors. -/

set_option autoImplicit false

namespace Tests.EvmYul

open Solcore.Core (Word)
open Solcore.Evm hiding Block
open Solcore.Evm.Yul

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def decodeIO {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private inductive Expected where
  | done | halt (h : Halt) | refused (op : Opcode)
  deriving Repr

/-- The expectations are keyed by fixture metadata, independently of the decoded tree. -/
private def expected (fn : String) (index : Nat) : Expected :=
  match fn with
  | "std:dispatch.impl#ExecMethod<Fallback($0,(),(),$1)>.exec" | "std:opcodes.stop" => .halt .stop
  | "std:opcodes.return_" => .halt (.output [])
  | "std:opcodes.revert_" => .halt (.revert [])
  | "std:opcodes.invalid" => .halt .invalid
  | "main:main.myrevert" => .halt (.revert (List.replicate 32 0))
  | "std:opcodes.gas" => .refused .gas
  | "std:opcodes.create" => .refused .create
  | "std:opcodes.create2" => .refused .create2
  | "std:opcodes.delegatecall" => .refused .delegatecall
  | "std:opcodes.call" => .refused .call
  | "std:opcodes.callcode" => .refused .callcode
  | "std:opcodes.staticcall" => .refused .staticcall
  | "std:opcodes.selfdestruct" => .refused .selfdestruct
  | "main:main.MiniERC20.$solcore$constructor$start" | "main:main.Ownable.$solcore$constructor$start" =>
    if index == 1 then .done else .refused .datasize
  | _ => .done

private def describe : Outcome → String
  | .refused why => s!"refused {repr why}"
  | .halt h _ => s!"halt {repr h}"
  | .done .. => "done"
  | .outOfFuel => "outOfFuel"

private def fixture : IO Unit := do
  let text ← IO.FS.readFile "Tests/Fixtures/Yul/assembly-blocks.json"
  let rows ← decodeIO ((Lean.Json.parse text).bind (·.getArr?))
  check "assembly fixture count" (rows.size == 92)
  for row in rows do
    let (doc, fn, idx, params, json) ← decodeIO do
      return (← (← row.getObjVal? "document").getStr?, ← (← row.getObjVal? "function").getStr?,
        ← (← row.getObjVal? "block").getNat?, ← (← row.getObjVal? "params").getNat?,
        ← row.getObjVal? "body")
    let label := s!"{doc}/{fn}[{idx}]"
    let b ← decodeIO ((Block.ofJson? params json).mapError (fun msg => s!"{label}: {msg}"))
    check s!"{label} syntax needs fuel" b.straight
    let result := b.run 0 (fun _ => some Word.zero) {}
    let want := expected fn idx
    let ok := match want, result with
      | .done, .done .. => true
      | .halt h, .halt actual _ => h == actual
      | .refused op, .refused (.opcode actual _) => op == actual
      | _, _ => false
    check s!"{label} expected {repr want}, got {describe result}" ok

private abbrev w := Word.ofNatModulo
private abbrev lit (n : Nat) : Expr := .lit (.word (w n))
private abbrev var (n : String) : Expr := .var (.yul n)
private abbrev srcVar (i : Nat) : Expr := .var (.source i)
private abbrev builtin (op : Opcode) (es : List Expr) : Expr := .call (.opcode op) (.ofList es)
private abbrev call (n : String) (es : List Expr := []) : Expr := .call (.function n) (.ofList es)
private abbrev block := Block.ofList
private abbrev set (i : Nat) (e : Expr) : Stmt := .assign [.source i] e
private abbrev put (n : String) (e : Expr) : Stmt := .assign [.yul n] e

private def exec (fuel : Nat) (stmts : List Stmt) : Outcome :=
  (block stmts).run fuel (fun _ => none) {}

private def resultWords (label : String) (result : Outcome) (words : List (Nat × Word)) : IO Unit := do
  match result with
  | .done source _ => for (i, v) in words do check s!"{label} source {i}" (source i == some v)
  | other => throw (IO.userError s!"{label}: {describe other}")

private def refusal (label : String) (result : Outcome) (expected : Reason) : IO Unit := do
  match result with
  | .refused r => check s!"{label}: {repr r}, expected {repr expected}" (r == expected)
  | other => throw (IO.userError s!"{label}: {describe other}")

private def exhausted (label : String) (result : Outcome) : IO Unit :=
  check label (match result with | .outOfFuel => true | _ => false)

private def loops : IO Unit := do
  let bump := put "i" (builtin .add [var "i", lit 1])
  let isI := fun n => builtin .eq [var "i", lit n]
  let loop := Stmt.for_ (block [.let_ [.yul "i"] none]) (builtin .lt [var "i", lit 9])
    (block [bump, set 1 (var "i")]) (block [
      .if_ (isI 1) (block [.continue_]), .if_ (isI 3) (block [.break_]),
      set 0 (builtin .add [srcVar 0, var "i"])])
  exhausted "loop needs four iterations" (exec 3 [set 0 (lit 5), loop])
  resultWords "continue runs post, break skips post" (exec 4 [set 0 (lit 5), loop]) [(0, w 7), (1, w 3)]
  refusal "init name escapes" (exec 4 [set 0 (lit 5), loop, set 3 (var "i")]) (.unknownVar (.yul "i"))
  resultWords "initial false costs nothing" (exec 0 [.for_ .nil (lit 0) .nil (block [.leave])]) []
  refusal "break in init" (exec 0 [.for_ (block [.break_]) (lit 0) .nil .nil]) (.control "for init" .break_)
  refusal "continue in post" (exec 1 [.for_ .nil (lit 1) (block [.continue_]) .nil])
    (.control "for post" .continue_)
  refusal "function inside init" (exec 0 [.for_ (block [.block (block [.function "f" [] [] .nil])])
    (lit 0) .nil .nil]) .functionInLoopInit
  let choose := fun n tail => Stmt.switch (lit n)
    (.cons (.word (w 2)) (block [set 0 (lit 12)]) tail)
  resultWords "case" (exec 0 [choose 2 (.default_ (block [.break_]))]) [(0, w 12)]
  resultWords "default" (exec 0 [choose 3 (.default_ (block [set 0 (lit 13)]))]) [(0, w 13)]
  resultWords "no default" (exec 0 [set 0 (lit 17), choose 3 .nil]) [(0, w 17)]
  refusal "duplicate cases" (exec 0 [choose 2 (.cons (.word (w 2)) .nil .nil)]) (.duplicateCase (w 2))

private def functions : IO Unit := do
  let pair := Stmt.function "pair" ["x"] ["a", "b"]
    (block [put "a" (var "x"), .leave, put "b" (lit 99)])
  resultWords "forward call and multiple returns" (exec 1 [
    .assign [.source 1, .source 2] (call "pair" [lit 42]), pair]) [(1, w 42), (2, w 0)]
  let fact := Stmt.function "fact" ["n"] ["r"] (block [
    .if_ (builtin .iszero [var "n"]) (block [put "r" (lit 1), .leave]),
    put "r" (builtin .mul [var "n", call "fact" [builtin .sub [var "n", lit 1]]])])
  let recursive := [set 0 (call "fact" [lit 4]), fact]
  exhausted "recursion needs five calls" (exec 4 recursive)
  resultWords "recursion" (exec 5 recursive) [(0, w 24)]
  let next := Stmt.function "next" [] ["r"] (block [
    put "r" (builtin .add [builtin .sload [lit 0], lit 1]),
    .expr (builtin .sstore [lit 0, var "r"])])
  let effect := [set 0 (builtin .sub [call "next", call "next"]), next]
  exhausted "sibling calls share the budget" (exec 1 effect)
  resultWords "right argument writes 1, left writes 2" (exec 2 effect) [(0, w 1)]
  let outer := Stmt.function "outer" [] [] (block [.expr (call "inner")])
  let inner := Stmt.function "inner" [] [] .nil
  resultWords "sibling functions visible" (exec 2 [.block (block [.expr (call "outer")]), outer, inner]) []
  refusal "callee cannot see caller's nested function"
    (exec 2 [outer, .block (block [inner, .expr (call "outer")])]) (.unknownFunction "inner")
  refusal "callee cannot read outer variable" (exec 1 [.let_ [.yul "x"] (some (lit 5)),
    .function "f" [] ["r"] (block [put "r" (var "x")]), set 0 (call "f")]) (.unknownVar (.yul "x"))
  refusal "callee cannot read source" (exec 1 [set 0 (lit 3),
    .function "f" [] ["r"] (block [put "r" (srcVar 0)]), set 1 (call "f")]) (.sourceInFunction 0)
  refusal "cannot redeclare hidden name" (exec 1 [.let_ [.yul "x"] none,
    .function "f" [] [] (block [.let_ [.yul "x"] none]), .expr (call "f")]) (.duplicate (.yul "x"))
  refusal "callee cannot write source" (exec 1 [.function "f" [] [] (block [set 0 (lit 4)]),
    .expr (call "f")]) (.sourceInFunction 0)
  let early := Stmt.function "f" [] ["x"] (block [
    .for_ .nil (lit 1) .nil (block [put "x" (lit 42), .leave]), put "x" (lit 0)])
  resultWords "leave crosses loop" (exec 2 [early, set 0 (call "f")]) [(0, w 42)]

private def namesAndValues : IO Unit := do
  let decl := Stmt.let_ [.yul "x"] none
  resultWords "outer assignment survives block" (exec 0 [decl, .block (block [put "x" (lit 1)]),
    set 0 (var "x")]) [(0, w 1)]
  resultWords "siblings may reuse names" (exec 0 [
    .block (block [decl, put "x" (lit 9)]), .block (block [decl, set 0 (var "x")])]) [(0, w 0)]
  refusal "inner variable expires" (exec 0 [.block (block [decl]), set 0 (var "x")]) (.unknownVar (.yul "x"))
  refusal "shadow" (exec 0 [decl, .block (block [decl])]) (.duplicate (.yul "x"))
  refusal "own initializer" (exec 0 [.let_ [.yul "x"] (some (var "x"))]) (.unknownVar (.yul "x"))
  refusal "unknown source" (exec 0 [set 1 (srcVar 0)]) (.unknownVar (.source 0))
  refusal "unresolved function" (exec 0 [.expr (call "f")]) (.unknownFunction "f")
  refusal "assignment arity" (exec 0 [.assign [.source 0, .source 1] (lit 0)]) (.arity "assignment" 2 1)
  refusal "let arity" (exec 0 [.let_ [.yul "r"] (some (builtin .pop [lit 0]))]) (.arity "let" 1 0)
  refusal "nonempty expression statement" (exec 0 [.expr (lit 0)]) (.arity "expression statement" 0 1)
  for (st, m) in [(Stmt.break_, Mode.break_), (.continue_, .continue_), (.leave, .leave)] do
    refusal "escaped control" (exec 0 [st]) (.control "top level" m)
  resultWords "UTF-8 left aligned" (exec 0 [set 0 (.lit (.string "é"))]) [(0, w (0xc3a9 * 2^240))]
  let long := String.ofList (List.replicate 33 'a')
  refusal "long word" (exec 0 [set 0 (.lit (.string long))]) (.longString 33)
  refusal "invalid case after match" (exec 0 [
    .switch (lit 0) (.cons (.word (w 0)) .nil (.cons (.string long) .nil .nil))]) (.longString 33)
  for op in [Opcode.dataoffset, .datasize] do
    refusal "object label" (exec 0 [set 0 (builtin op [.lit (.string long)])]) (.opcode op .objectLayoutUnavailable)

private def decoder : IO Unit := do
  let parse := fun p text => (Lean.Json.parse text).bind (Block.ofJson? p)
  let wired ← decodeIO (parse 1 r#"[
    {"k":"function","name":"f","params":["p"],"rets":["r"],"body":[
      {"k":"switch","value":{"k":"yul","yul":"p"},"cases":[{"lit":{"k":"bool","value":true},"body":[
        {"k":"assign","names":[{"yul":"r"}],"value":{"k":"str","value":"x"}},{"k":"leave"}]}],
       "default":[{"k":"block","body":[]}]}]},
    {"k":"let","names":[{"yul":"i"}]},
    {"k":"for","init":[],"cond":{"k":"bool","value":true},"post":[{"k":"continue"}],"body":[{"k":"break"}]},
    {"k":"assign","names":[{"local":0,"name":"dst"}],"value":{"k":"call","name":{"function":"f"},
      "args":[{"k":"param","index":0,"name":"arg"}]}},
    {"k":"assign","names":[{"index":0,"name":"arg"}],"value":{"k":"local","local":0,"name":"dst"}}]"#)
  let x := w (0x78 * 2^248)
  resultWords "decoded names, switch, for, function" (wired.run 2 (fun _ => some (w 1)) {}) [(0,x),(1,x)]
  let maximum := toString (2^256 - 1 : Nat)
  let literalBody := fun val =>
    "[{\"k\":\"assign\",\"names\":[{\"local\":0,\"name\":\"r\"}],\"value\":{\"k\":\"lit\",\"int\":\"" ++ val ++ "\"}}]"
  let maxBlock ← decodeIO (parse 0 (literalBody maximum))
  resultWords "largest word" (maxBlock.run 0 (fun _ => none) {}) [(0, Word.maximum)]
  for (input, where_) in [
      (literalBody (toString (2^256 : Nat)), "body[0].value.int"),
      (literalBody "0xff", "body[0].value.int"), (literalBody "", "body[0].value.int"),
      (r#"[{"k":"expr","e":{"k":"call","name":{"opcode":"unknown"},"args":[]}}]"#, "body[0].e.name.opcode"),
      (r#"[{"k":"unknown"}]"#, "body[0].k"),
      (r#"[{"k":"expr","e":{"k":"unknown"}}]"#, "body[0].e.k"),
      (r#"[{"k":"if","cond":{"k":"bool","value":true}}]"#, "body[0].body"),
      (r#"[{"k":"let","names":[],"init":null}]"#, "body[0].init.k"),
      (r#"[{"k":"assign","names":[{"local":0}],"value":null}]"#, "body[0].names[0].name"),
      (r#"[{"k":"expr","e":{"k":"param","index":1,"name":"bad"}}]"#, "body[0].e.index"),
      (r#"[{"k":"switch","value":{"k":"bool","value":false},"cases":[],"default":null}]"#, "body[0].default"),
      (r#"[{"k":"function","name":"f","params":[0],"rets":[],"body":[]}]"#, "body[0].params[0]")] do
    match parse 1 input with
    | .ok _ => throw (IO.userError s!"accepted malformed input {input}")
    | .error e => check s!"missing error path {where_} in {e}" (e.contains where_)

def run : IO Unit := do
  fixture
  loops
  functions
  namesAndValues
  decoder

end Tests.EvmYul
