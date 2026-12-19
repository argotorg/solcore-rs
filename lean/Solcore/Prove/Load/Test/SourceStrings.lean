import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment

namespace Solcore.Prove.Load.Test.SourceStrings
open Frontend SourceInference TypeSystem

private def standard : String := "pragma solcore;
export { string, memory, Error, concatLit, strlenLit, keccakLit, keccakWordLit, revertLit };
enum string {}
enum memory<t> { memory(word) }
enum Error { Msg(memory<string>) }
impl Str<Error> { function fromString(s: string) returns (Error) { return Error.Msg(Str.fromString(s)); } }
function concatLit(comptime x: string, comptime y: string) returns (string) { return x; }
function strlenLit(comptime x: string) returns (word) { return 0; }
function keccakLit(comptime x: string) returns (word) { return 0; }
function keccakWordLit(comptime x: word) returns (word) { return 0; }
function revertLit(comptime x: string) returns (()) { return; }
function raw(s: string) returns (string) { return Str.fromString(s); }
function allocated(s: string) returns (memory<string>) { return Str.fromString(s); }
function converted(s: string) returns (Error) { return Str.fromString(s); }
function direct(x: word) returns (word) { return keccakWordLit(x); }
function pointer() returns (function(word) returns (word)) { return keccakWordLit; }
function rawLiteral() returns (string) { return \"é🙂\"; }
function memLiteral() returns (memory<string>) { return \"é🙂\"; }
function errorLiteral() returns (Error) { return \"é🙂\"; }
function nested() returns (word) { let s = strlenLit(concatLit(\"é\", \"🙂\")); return s; }
function explicitLiteral() returns (Error) { return Str.fromString(\"🙂\"); }
"

private def tests : Except String Unit := do
  let parse (name text : String) := (StandardReach.parseStandard ⟨name, text⟩).mapError reprStr
  let file ← parse "std.sol" standard
  let raw : Workspace.RawWorkspace := ⟨"client.sol", [⟨"client.sol",
    "pragma solcore; function concatLit(x: word) returns (word) { return x; }"⟩], []⟩
  let ws ← (Workspace.validate raw).mapError reprStr
  let some m := ws.files.head? | throw "missing client"
  let client ← (StandardReach.parseWithin m).mapError reprStr
  let env ← (buildProgramEnvironment [client, file]).mapError reprStr
  let env ← Frontend.SourcePrelude.prepareEnvironment {env with profile := .fullSource}
  let sigs ← (buildProgramSignatures env).mapError reprStr
  let some mem := SourceTypeItem.memory.declaration? env | throw "missing memory"
  let some err := sigs.dataTypes.find? (·.name == "Error") | throw "missing Error"
  let some decl := env.standardFunction? ["std"] "strlenLit" | throw "missing owner"
  let ctx : Context := {environment := env, signatures := sigs, scope := .ofDeclaration decl}
  for (name, op) in [("strlenLit", .length), ("concatLit", .concat), ("keccakLit", .keccak),
      ("keccakWordLit", .keccakWord), ("revertLit", .revert)] do
    let some fn := sigs.functions.find? (fun fn => fn.id.moduleId.library == .standard && fn.name == name) | throw name
    let checked ← (Frontend.SourcePrelude.checkFunctionBody env sigs fn).mapError reprStr
    let prim := checked.typedBody.nodes.any fun
      | .expression {form := .stringPrim which args, ..} => which == op && args.length == fn.parameters.length
      | _ => false
    unless prim && Frontend.SourcePrelude.Strings.intrinsic? env fn == some op do throw name
    for bad in [{fn with returnComptime := true},
        {fn with parameters := fn.parameters.map fun p => {p with comptime := false}},
        {fn with returnTypes := [.bool]}, {fn with scheme := {fn.scheme with body := .bool}}] do
      let .error (.unsupportedExpression why) := Frontend.SourcePrelude.Strings.wrapper env bad op
        | throw s!"accepted a malformed {name}"
      unless why.contains name do throw why
  let some user := sigs.functions.find? (·.id.moduleId.library == .main) | throw "missing client function"
  unless (Frontend.SourcePrelude.Strings.intrinsic? env user).isNone &&
      (Frontend.SourcePrelude.Strings.wrapper env user .concat).isOk == false do throw "user intrinsic"
  let plain ← (Frontend.SourcePrelude.checkFunctionBody env sigs user).mapError reprStr
  unless plain.typedBody.nodes.any (fun
      | .expression {form := .reference "x" (.local _), ..} => true | _ => false) do throw "missing user body"
  let some chosen := env.standardFunction? ["std"] "keccakWordLit" | throw "missing wrapper"
  for name in ["raw", "allocated", "converted", "direct", "pointer"] do
    let some fn := sigs.functions.find? (·.name == name) | throw name
    let checked ← (Frontend.SourcePrelude.checkFunctionBody env sigs fn).mapError (fun e => s!"{name}: {repr e}")
    let seen := checked.typedBody.nodes.any fun
      | .expression {form := .reference _ (.declaration i), ..} => name ∈ ["direct", "pointer"] && i.declaration == chosen.id
      | .expression {form := .reference "s" (.local _), ..} => name == "raw"
      | .expression {form := .stringPrim .allocWord [_], ..} => name == "allocated"
      | .expression {form := .methodCall _ "fromString" [] [_], ..} => name == "converted"
      | _ => false
    unless seen do throw s!"missing conversion or wrapper at {name}"
  for (name,kind) in [("rawLiteral","raw"),("memLiteral","memory"),("errorLiteral","method"),
      ("nested","raw"),("explicitLiteral","method")] do
    let some fn := sigs.functions.find? (·.name == name) | throw name
    let body ← (Frontend.SourcePrelude.checkFunctionBody env sigs fn).mapError fun e => s!"{name}: {repr e}"
    let forms := body.typedBody.nodes.filterMap fun
      | .expression e => some e.form | _ => none
    unless forms.any (· matches .stringPrim (.literal _) []) do throw s!"{name}: no bytes"
    if kind == "memory" && !forms.any (· matches .stringPrim .allocWord [_]) then throw "no real allocation"
    if kind == "method" && !forms.any (· matches .methodCall _ "fromString" [] [_]) then throw "no conversion evidence"
    if forms.any (fun | .reference n _ => n.startsWith "$solcore$string$" | _ => false) then throw "unresolved literal"
  let text := "1234567890123456789012345678901é🙂"
  for target in [Ty.string, Ty.nominal mem.id [.string], Ty.nominal err.id []] do
    let (id, start) := (State.initial decl.id []).allocateExpressionId
    let (_, state) ← (Frontend.SourcePrelude.Strings.literal ctx decl.source.span id
      ("\"" ++ text ++ "\"") (some target) start).mapError reprStr
    let finished ← (Frontend.SourcePrelude.Strings.finish ctx state).mapError reprStr
    let res ← (Detail.finalize ctx target finished [.expression id]).mapError reprStr
    let some root := res.typedSource.lookupExpression? id | throw "missing root"
    unless res.typedSource.nodes.any (fun
        | .expression {form := .stringPrim (.literal bs) [], ..} => bs == text.toUTF8.toList
        | _ => false) do throw "literal bytes changed"
    match root.form with
    | .stringPrim (.literal _) [] => unless target == .string do throw "wrong raw path"
    | .constructor ctor [arg] =>
      let some alloc := res.typedSource.lookupExpression? arg | throw "missing allocation"
      unless ctor.resultType == target && (alloc.form matches .stringPrim .allocWord [_]) do throw "wrong allocation"
    | .methodCall _ "fromString" [] [_] =>
      unless target == .nominal err.id [] && res.solvedRequirements.length == 1 do throw "wrong dictionary"
    | _ => throw "wrong conversion"

#eval IO.ofExcept tests

end Solcore.Prove.Load.Test.SourceStrings
