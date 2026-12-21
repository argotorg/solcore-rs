import Solcore.Frontend.Prepared.Contract.Syntax

/-! Generated argument copier and deployment start, checked as ordinary functions.
The two object-name literals stay in Yul for the linker. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open Syntax

namespace Y
private def var (s : SourceSpan) (n : String) : YulExpr := ⟨s, .identifier ⟨s, n⟩⟩
private def nat (s : SourceSpan) (n : Nat) : YulExpr := ⟨s, .literal ⟨s, .decimal (toString n)⟩⟩
private def object (s : SourceSpan) (n : String) : YulExpr := ⟨s, .literal ⟨s, .string ("\"" ++ n ++ "\"")⟩⟩
private def op (s : SourceSpan) (n : String) (xs : List YulExpr) : YulExpr := ⟨s, .call ⟨s, n⟩ ⟨s, xs⟩⟩
private def stmt (e : YulExpr) : YulStmt := ⟨e.span, .expression e⟩
private def bind (s : SourceSpan) (n : String) (v : YulExpr) : YulStmt :=
  ⟨s, .letDecl ⟨⟨s, n⟩, []⟩ (some v)⟩
end Y

private def copyCode (s : SourceSpan) (contract : String) : Statement :=
  let n := Y.nat s
  let v := Y.var s
  let op := Y.op s
  ⟨s, .assembly [
    Y.bind s "programSize" (op "datasize" [Y.object s (contract ++ "Deploy")]),
    Y.bind s "argSize" (op "sub" [op "codesize" [], v "programSize"]),
    ⟨s, .assign ⟨⟨s, "memoryDataOffset"⟩, []⟩ (op "mload" [n 64])⟩,
    Y.bind s "payloadOffset" (op "add" [v "memoryDataOffset", n 32]),
    Y.stmt (op "mstore" [n 64, op "add" [v "payloadOffset", v "argSize"]]),
    Y.stmt (op "mstore" [v "memoryDataOffset", v "argSize"]),
    Y.stmt (op "codecopy" [v "payloadOffset", v "programSize", v "argSize"])]⟩

def copyArgumentsBody (s : SourceSpan) (contract : String) (argsType : TypeExpr) (arity : Nat) : Block :=
  if arity == 0 then ⟨s, [ret (unit s)]⟩ else
    let v := ident s
    let named := fun n => namedType s n
    let bytes := named "bytes"
    let mem := namedType s "memory" [bytes]
    let decode := call s "abi_decode" [v "source", ⟨s, .proxy s argsType⟩,
      ⟨s, .proxy s (named "MemoryWordReader")⟩]
    ⟨s, [bind s "res" argsType none, bind s "memoryDataOffset" (named "word") none,
      copyCode s contract, bind s "source" mem (call s "memory" [v "memoryDataOffset"]),
      ⟨s, .assignValue (v "res") ⟨s, .equal⟩ decode⟩, ret (v "res")]⟩

private def unpack (s : SourceSpan) : List String → Pattern
  | [] => ⟨s, .tuple ⟨s, []⟩⟩
  | [n] => ⟨s, .binder ⟨s, n⟩⟩
  | n :: m :: ns => ⟨s, .tuple ⟨s, [⟨s, .binder ⟨s, n⟩⟩, unpack s (m :: ns)]⟩⟩

def deploymentBody (s : SourceSpan) (contract initName copyName : String)
    (argsType : TypeExpr) (arity : Nat) (payable : Bool) : Block := Id.run do
  let n := Y.nat s
  let op := Y.op s
  let dataSize := fun name => op "datasize" [Y.object s name]
  let setup := ⟨s, .assembly [Y.stmt (op "mstore" [n 64, op "memoryguard" [n 128]]),
    ⟨s, .ifThen (op "lt" [op "codesize" [], dataSize (contract ++ "Deploy")])
      [Y.stmt (op "revert" [n 0, n 0])]⟩]⟩
  let guardValue := ⟨s, .assembly [⟨s, .ifThen (op "callvalue" [])
    [Y.stmt (op "mstore" [n 0, ⟨s, .literal ⟨s, .hexadecimal "0xb5988ea3"⟩⟩]),
     Y.stmt (op "revert" [n 28, n 4])]⟩]⟩
  let args := ident s "conargs"
  let invoke := fun xs => exprStmt (call s initName xs)
  let invokeInit : Statement := match arity with
    | 0 => invoke []
    | 1 => invoke [args]
    | k + 2 =>
      let ns := (List.range (k + 2)).map (fun i => "conarg" ++ toString i)
      let arm : MatchCase := ⟨s, ⟨unpack s ns, ⟨s, [invoke (ns.map (ident s))]⟩⟩⟩
      ⟨s, .matchWith ⟨s, ⟨args, []⟩⟩ ⟨s, ⟨[arm], none⟩⟩⟩
  let finish := ⟨s, .assembly [Y.bind s "size" (dataSize contract),
    Y.stmt (op "codecopy" [n 0, op "dataoffset" [Y.object s contract], Y.var s "size"]),
    Y.stmt (op "return" [n 0, Y.var s "size"])]⟩
  return ⟨s, [setup] ++ (if payable then [] else [guardValue]) ++
    [bind s "conargs" argsType (call s copyName []), invokeInit, finish]⟩

end Solcore.Frontend.Prepared.Contract
