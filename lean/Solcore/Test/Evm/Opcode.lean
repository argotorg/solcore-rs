import Solcore.Test.Evm.Outside

/-! End-to-end opcode tests, from the Yul spelling to the observable frame outcome. -/

set_option autoImplicit false

namespace Tests.EvmOpcodes

open Solcore.Core (Word)
open Solcore.Evm

private abbrev w := Word.ofIntModulo

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def invoke (name : String) (args : List Int) (returnsWord : Bool) (s : State) :
    IO Result := do
  let some op := Opcode.ofName? name | throw (IO.userError s!"missing opcode {name}")
  require (op.arity == args.length && op.returnsWord == returnsWord) s!"{name} signature"
  let words := args.map w
  match op.run (Word.zero :: words) s with
  | .refused which (.wrongArity expected actual) =>
    require (which == op && expected == args.length && actual == args.length + 1)
      s!"{name} arity diagnostic"
  | _ => throw (IO.userError s!"{name} accepted an extra operand")
  return op.run words s

private def checkWord (name : String) (args : List Int) (expected : Int) (s : State := {}) :
    IO State := do
  match ← invoke name args true s with
  | .next (some value) t =>
    require (value == w expected) s!"{name}{args} expected {(w expected).val}, got {value.val}"
    return t
  | result => throw (IO.userError s!"{name}{args} returned {repr result}")

private def write (name : String) (args : List Int) (s : State) : IO State := do
  match ← invoke name args false s with
  | .next none t => return t
  | result => throw (IO.userError s!"{name}{args} returned {repr result}")

private def checkHalt (name : String) (args : List Int) (expected : Halt) (s : State)
    (returnsWord := false) : IO State := do
  match ← invoke name args returnsWord s with
  | .halt reason t =>
    require (reason == expected) s!"{name}{args} expected {repr expected}, got {repr reason}"
    return t
  | result => throw (IO.userError s!"{name}{args} returned {repr result}")

private def words : IO Unit := do
  let maximum : Int := 2 ^ 256 - 1
  let minimum : Int := -(2 ^ 255)
  for (name, args, expected) in [
      ("add", [maximum, 1], 0), ("sub", [7, 11], -4), ("mul", [7, 9], 63),
      ("div", [17, 5], 3), ("div", [17, 0], 0),
      ("mod", [17, 5], 2), ("mod", [17, 0], 0),
      ("sdiv", [-7, 2], -3), ("sdiv", [minimum, -1], minimum), ("sdiv", [-7, 0], 0),
      ("smod", [-7, 2], -1), ("smod", [7, -2], 1), ("smod", [-7, 0], 0),
      ("exp", [2, 256], 0), ("exp", [0, 0], 1),
      ("signextend", [0, 128], -128), ("signextend", [1, -65535], 1),
      ("signextend", [32, 128], 128),
      ("lt", [1, 2], 1), ("lt", [-1, 0], 0), ("gt", [2, 1], 1),
      ("slt", [-1, 0], 1), ("sgt", [0, -1], 1),
      ("eq", [5, 5], 1), ("eq", [5, 6], 0), ("iszero", [0], 1), ("iszero", [256], 0),
      ("and", [12, 10], 8), ("or", [12, 10], 14), ("xor", [12, 10], 6),
      ("not", [0], -1), ("byte", [0, 171 * 2 ^ 248], 171), ("byte", [32, -1], 0),
      ("shl", [3, 5], 40), ("shl", [256, 1], 0), ("shr", [3, 40], 5), ("shr", [256, -1], 0),
      ("sar", [1, -3], -2), ("sar", [257, -1], -1), ("sar", [256, 1], 0),
      ("clz", [0], 256), ("clz", [2 ^ 255], 0),
      ("addmod", [maximum, 1, 3], 1), ("addmod", [1, 2, 0], 0),
      ("mulmod", [2 ^ 255, 2, 3], 1), ("mulmod", [1, 2, 0], 0),
      ("memoryguard", [0x80], 0x80)] do
    discard <| checkWord name args expected
  discard <| write "pop" [42] {}

private def emptyHash : Int :=
  0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470

private def abcHash : Int :=
  0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45

private def frame : State := {
  call := {
    address := w (2 ^ 160 + 7), caller := w (2 ^ 160 + 8), origin := w (2 ^ 160 + 9)
    callvalue := w 10, gasprice := w 11, calldata := [0x12, 0x34], code := [1, 2, 3, 4] }
  block := {
    coinbase := w (2 ^ 160 + 12), timestamp := w 13, number := w 300, prevrandao := w 15
    gaslimit := w 16, chainid := w 17, basefee := w 18, blobbasefee := w 19
    blockhash := fun n => n.add (w 1), blobhash := fun i => if i = w 2 then w 88 else Word.zero }
  accounts := fun k =>
    if k = w 7 then { balance := w 20, code := [97, 98, 99] }
    else if k = w 8 then { nonce := w 1 }
    else if k = w 9 then { balance := w 1 }
    else {}
  returndata := [9, 8, 7]
}

private def environment : IO Unit := do
  let alias : Int := 2 ^ 160 + 7
  for (name, args, expected) in [
      ("address", [], 7), ("caller", [], 8), ("origin", [], 9), ("callvalue", [], 10),
      ("gasprice", [], 11), ("coinbase", [], 12), ("timestamp", [], 13), ("number", [], 300),
      ("prevrandao", [], 15), ("gaslimit", [], 16), ("chainid", [], 17), ("basefee", [], 18),
      ("blobbasefee", [], 19), ("selfbalance", [], 20), ("balance", [alias], 20),
      ("blobhash", [2], 88), ("blobhash", [3], 0),
      ("blockhash", [44], 45), ("blockhash", [43], 0), ("blockhash", [299], 300),
      ("blockhash", [300], 0), ("blockhash", [301], 0),
      ("extcodesize", [alias], 3), ("extcodehash", [alias], abcHash),
      ("extcodehash", [8], emptyHash), ("extcodehash", [9], emptyHash), ("extcodehash", [10], 0),
      ("calldatasize", [], 2), ("calldataload", [0], 0x1234 * 2 ^ 240),
      ("calldataload", [1], 0x34 * 2 ^ 248), ("calldataload", [-1], 0),
      ("codesize", [], 4), ("returndatasize", [], 3)] do
    discard <| checkWord name args expected frame

private def storage : IO Unit := do
  let s ← write "sstore" [4, 17] frame
  let s ← write "sstore" [5, 18] s
  let s ← write "tstore" [4, 19] s
  let s ← write "tstore" [5, 20] s
  for (name, key, expected) in [("sload", 4, 17), ("sload", 5, 18),
      ("tload", 4, 19), ("tload", 5, 20)] do
    discard <| checkWord name [key] expected s

private def backendMemory : IO Unit := do
  let upper : Int := 128 + 2 ^ 32
  let guards : List (Int × Int) := [(127, 128), (128, 128), (161, 161), (upper, upper), (upper + 1, 128)]
  for (g, expected) in guards do
    let t ← checkWord "memoryguard" [128] expected { outside := { cursor := 3, memoryGuard := w g } }
    require (t.outside.cursor == 3) "memoryguard consumed an answer"
  let s : State := {
    memorySize := 96
    outside := {
      cursor := 3
      msizeAt := fun i => Word.ofNatModulo (32 * (i + 1))
      gasAt := fun i => Word.ofNatModulo (100 - i) } }
  let t ← checkWord "msize" [] 128 s
  require (t.outside.cursor == 4 && t.memorySize == 96) "msize changed the wrong field"
  let t ← checkWord "gas" [] 96 t
  let t ← checkWord "msize" [] 192 t
  require (t.outside.cursor == 6) "msize and gas must share the cursor"

private def memory : IO Unit := do
  let s ← write "mcopy" [-1, -1, 0] frame
  let s ← checkWord "keccak256" [-1, 0] emptyHash s
  require (s.memorySize == 0) "empty ranges grew memory"
  let s ← write "mstore" [1, 0xEF * 2 ^ 248 + 0x42] s
  require (s.memorySize == 64) "unaligned store extent"
  let s ← checkWord "mload" [1] (0xEF * 2 ^ 248 + 0x42) s
  require (s.memory 1 == 0xEF && s.memory 32 == 0x42) "unaligned big-endian word"
  let s ← write "mstore8" [31, 0x1ab] s
  discard <| checkWord "mload" [1] (0xEF * 2 ^ 248 + 0xab42) s
  let s ← checkWord "mload" [65] 0 s
  require (s.memorySize == 128) "unaligned load extent"

  let s ← write "codecopy" [0, 0, 4] frame
  let right ← write "mcopy" [1, 0, 3] s
  let left ← write "mcopy" [0, 1, 3] s
  require (readBytes right.memory 0 4 == [1, 1, 2, 3]) "overlap to the right"
  require (readBytes left.memory 0 4 == [2, 3, 4, 4]) "overlap to the left"
  let fromHigh ← write "mcopy" [0, 64, 1] s
  require (fromHigh.memorySize == 96) "copy source extent"
  let copies : List (String × List Int × Bytes) := [
      ("calldatacopy", [], [0x34, 0, 0]), ("codecopy", [], [2, 3, 4]),
      ("extcodecopy", [2 ^ 160 + 7], [98, 99, 0])]
  for (name, extra, expected) in copies do
    let copied ← write name (extra ++ [0, 1, 3]) s
    require (readBytes copied.memory 0 3 == expected) s!"{name} source"
    let padded ← write name (extra ++ [0, -1, 3]) s
    require (readBytes padded.memory 0 4 == [0, 0, 0, 4]) s!"{name} zero fill"
  let s ← write "returndatacopy" [5, 1, 2] s
  require (readBytes s.memory 5 2 == [8, 7]) "return data slice"
  let s ← write "extcodecopy" [7, 1, 0, 3] s
  discard <| checkWord "keccak256" [1, 3] abcHash s

private def boundaries : IO Unit := do
  let s ← write "returndatacopy" [-1, 3, 0] frame
  require (s.memorySize == 0) "empty return data copy grew memory"
  for (name, args, returnsWord) in [
      ("returndatacopy", [64, 4, 0], false), ("returndatacopy", [64, 2, 2], false),
      ("returndatacopy", [-1, 0, 2], false), ("mload", [-31], true),
      ("mstore", [-31, 1], false), ("mcopy", [64, -1, 2], false),
      ("mcopy", [-1, 64, 2], false), ("keccak256", [-1, 2], true),
      ("log0", [-1, 2], false), ("return", [-1, 2], false), ("revert", [-1, 2], false)] do
    let t ← checkHalt name args .invalid s returnsWord
    require (t.memorySize == 0 && t.logs.isEmpty) s!"{name} modified state before checking bounds"
  let t ← write "mstore8" [-1, 0xff] s
  require (t.memorySize == 2 ^ 256 && t.memory (2 ^ 256 - 1) == 0xff) "last addressable byte"
  discard <| checkWord "mload" [-32] 0xff t

private def logsAndHalts : IO Unit := do
  let mut s ← write "mstore8" [31, 0x42] frame
  let mut expected : List Log := []
  for n in List.range 5 do
    let topics := (List.range n).map (fun i => Int.ofNat (n + i + 1))
    s ← write s!"log{n}" ([31, 2] ++ topics) s
    expected := expected ++ [⟨topics.map w, [0x42, 0]⟩]
    require (s.logs == expected && s.memorySize == 64) s!"log{n} data, topics or ordering"
  discard <| checkHalt "stop" [] .stop s
  discard <| checkHalt "invalid" [] .invalid s
  for (name, reason) in [("return", Halt.output), ("revert", Halt.revert)] do
    let t ← checkHalt name [31, 2] (reason [0x42, 0]) s
    require (t.logs == expected) s!"{name} lost frame state"
    let t ← checkHalt name [64, 1] (reason [0]) s
    require (t.memorySize == 96) s!"{name} did not expand memory"
    let t ← checkHalt name [-1, 0] (reason []) s
    require (t.memorySize == 64) s!"empty {name} expanded memory"

private def refusals : IO Unit := do
  for name in ["dataoffset", "datasize"] do
    match ← invoke name [0] true frame with
    | .refused which .objectLayoutUnavailable =>
      require (some which == Opcode.ofName? name) s!"wrong refusal for {name}"
    | result => throw (IO.userError s!"{name} returned {repr result}")
  match Opcode.run .mstore [] frame with
  | .refused .mstore (.wrongArity 2 0) => pure ()
  | _ => throw (IO.userError "mstore accepted missing operands")
  require ((Opcode.ofName? "ADD").isNone && (Opcode.ofName? "missing").isNone) "unknown spelling"

def run : IO Unit := do
  words
  environment
  storage
  backendMemory
  memory
  boundaries
  logsAndHalts
  refusals
  Tests.EvmOutside.run

end Tests.EvmOpcodes
