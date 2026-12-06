import Solcore.Evm.Yul

/-! The six object builtins on a two-section Yul object, `D` with the child `R`, the raw data
items `tag` and `alias` (one extent) and an immutable `key` read at two sites of `R`:

```
object "D" {
  code {
    datacopy(128, dataoffset("tag"), datasize("tag"))
    datacopy(130, dataoffset("alias"), datasize("alias"))
    datacopy(0, dataoffset("R"), datasize("R"))
    setimmutable(0, "key", 42)
    return(0, datasize("R"))
  }
  object "R" {
    code {
      mstore(0, loadimmutable("key"))
      mstore(32, loadimmutable("key"))
      mstore(64, linkersymbol("lib.sol:L"))
      return(0, 96)
    }
  }
  data "tag" hex"aabb"
  data "alias" hex"aabb"
}
```

The bytes are solc's for this object with `lib.sol:L` linked at `0x1234`: `D`'s section, `R`'s
template and `R` as solc patches it for the value 42. -/

set_option autoImplicit false

namespace Tests.EvmYul.Objects

open Solcore.Core (Word wordModulus)
open Solcore.Evm hiding Block
open Solcore.Evm.Yul

private def nibble (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (16 * nibble a + nibble b) :: hex rest
  | _ => []

private def word (n : Nat) : Word := Word.ofNatModulo n
private def num (n : Nat) : Expr := .lit (.word (word n))
private def str (s : String) : Expr := .lit (.string s)
private def op (o : Opcode) (args : List Expr) : Expr := .call (.opcode o) (Args.ofList args)
private def run (o : Opcode) (args : List Expr) : Stmt := .expr (op o args)

/-- `D`'s section: its code, `R` at 38 and the data at 137. -/
private def creation : Bytes := hex
  ("6002608960803960026089608239606360265f39602a5f8181600101526024015260635ff3fe" ++
   "7f00000000000000000000000000000000000000000000000000000000000000005f527f0000" ++
   "00000000000000000000000000000000000000000000000000000000000060205273000000000000" ++
   "000000000000000000000000123460405260605ff3aabb").toList

/-- `R`'s template: zeros at the sites 1 and 36, the library's address at 72. -/
private def template : Bytes := hex
  ("7f00000000000000000000000000000000000000000000000000000000000000005f527f0000" ++
   "00000000000000000000000000000000000000000000000000000000000060205273000000000000" ++
   "000000000000000000000000123460405260605ff3").toList

/-- `R` as solc relocates it for the value 42. -/
private def patched : Bytes := hex
  ("7f000000000000000000000000000000000000000000000000000000000000002a5f527f0000" ++
   "00000000000000000000000000000000000000000000000000000000002a60205273000000000000" ++
   "000000000000000000000000123460405260605ff3").toList

private def creationView : ObjectView :=
  { phase := .creation
    image := { path := ["D"], bytes := creation,
               embeds := [{ name := "R", offset := 38, size := 99 }] }
    data := [⟨"tag", 137, [0xaa, 0xbb]⟩, ⟨"alias", 137, [0xaa, 0xbb]⟩]
    template := some "R"
    patches := [⟨"key", [1, 36]⟩, ⟨"unused", []⟩] }

private def runtimeView : ObjectView :=
  { phase := .runtime
    image := { path := ["D", "R"], bytes := template }
    immutables := [⟨"key", [1, 36]⟩]
    links := [⟨"lib.sol:L", word 0x1234, [72]⟩] }

private def deploy : Yul.Block := .ofList [
  run .datacopy [num 128, op .dataoffset [str "tag"], op .datasize [str "tag"]],
  run .datacopy [num 130, op .dataoffset [str "alias"], op .datasize [str "alias"]],
  run .datacopy [num 0, op .dataoffset [str "R"], op .datasize [str "R"]],
  run .setimmutable [num 0, str "key", num 42],
  run .«return» [num 0, op .datasize [str "R"]]]

private def installed : Yul.Block := .ofList [
  run .mstore [num 0, op .loadimmutable [str "key"]],
  run .mstore [num 32, op .loadimmutable [str "key"]],
  run .mstore [num 64, op .linkersymbol [str "lib.sol:L"]],
  run .«return» [num 0, num 96]]

private def stateOf (code : Bytes) (view : Option ObjectView) : State :=
  { call := { code }, objectView? := view }

private def exec (b : Yul.Block) (s : State) : Outcome := b.run 8 (fun _ => none) s

private def output : Outcome → Option Bytes
  | .halt (.output bytes) _ => some bytes
  | _ => none

private def refusal : Outcome → Option Reason
  | .refused why => some why
  | _ => none

private def final : Outcome → Option State
  | .done _ s | .halt _ s => some s
  | _ => none

private def creationState := stateOf creation (some creationView)
private def runtimeState := stateOf patched (some runtimeView)

/-! Both views are the running code's, and both bodies are straight: they run at zero fuel. -/

#guard (creationView.check creation).isOk && (runtimeView.check patched).isOk
#guard deploy.straight && installed.straight && !deploy.objectFree && !installed.objectFree

/-! The deployment returns solc's relocated `R`: the template copied through `dataoffset` and
`datasize`, patched at both sites. The data copies share one extent. -/

#guard output (exec deploy creationState) == some patched
#guard (final (exec deploy creationState)).map (readBytes ·.memory 128 4) ==
  some [0xaa, 0xbb, 0xaa, 0xbb]

-- The installed instance reads the patched value at its first site, and the bound library.
#guard output (exec installed runtimeState) ==
  some (wordBytes (word 42) ++ wordBytes (word 42) ++ wordBytes (word 0x1234))

-- A pristine template reads zero: each instance reads its own installed code.
#guard output (exec installed (stateOf template (some runtimeView))) ==
  some (wordBytes (word 0) ++ wordBytes (word 0) ++ wordBytes (word 0x1234))

/-! `datasize` and `dataoffset` of the section itself exclude constructor arguments, and
`datacopy` copies from the running code with zero padding, with or without a view. -/

private def selfQuery : Yul.Block := .ofList [
  run .mstore [num 0, op .datasize [str "D"]],
  run .mstore [num 32, op .dataoffset [str "D"]],
  run .mstore [num 64, op .codesize []],
  run .datacopy [num 96, num 139, num 3],
  run .«return» [num 0, num 99]]

#guard output (exec selfQuery (stateOf (creation ++ [0xde, 0xad]) (some creationView))) ==
  some (wordBytes (word 139) ++ wordBytes (word 0) ++ wordBytes (word 141) ++ [0xde, 0xad, 0])

private def copyOnly : Yul.Block := .ofList [run .datacopy [num 0, num 0, num 2]]
#guard (final (exec copyOnly (stateOf creation none))).map (readBytes ·.memory 0 2) ==
  some [0x60, 0x02]

/-- `datacopy` takes words only, so a block of it runs the same whatever the view. -/
example (n : Nat) (s : State) (v : Option ObjectView) :
    copyOnly.run n (fun _ => none) (s.withView v) =
      (copyOnly.run n (fun _ => none) s).withView v :=
  copyOnly.run_withView rfl n _ s v

/-! `setimmutable` evaluates its value, then its base, once each, also for a key with no
sites; such a key stores nothing. -/

private def counted (name : String) (digit result : Nat) : Stmt :=
  .function name [] ["r"] (.ofList [
    run .sstore [num 0, op .add [op .mul [op .sload [num 0], num 10], num digit]],
    .assign [.yul "r"] (num result)])

private def order : Yul.Block := .ofList [
  counted "base" 2 0, counted "value" 1 42,
  run .setimmutable [.call (.function "base") .nil, str "unused", .call (.function "value") .nil]]

#guard match exec order creationState with
  | .done _ s => (sload (word 0) s).val == 12 && s.memorySize == 0
  | _ => false

/-! Each site is `base + site`, a word addition; a store past the address space halts with the
stores before it kept. -/

private def patchAt (base value : Nat) : Yul.Block :=
  .ofList [run .setimmutable [num base, str "key", num value]]

#guard (final (exec (patchAt (wordModulus - 1) 7) creationState)).map
  (fun s => readWord s.memory 0 == word 7 && readWord s.memory 35 == word 7) == some true

#guard match exec (patchAt (wordModulus - 50) 13) creationState with
  | .halt .invalid s => readWord s.memory (wordModulus - 49) == word 13
  | _ => false

/-! The rules only say what each builtin does: a template copied after `setimmutable` covers
the stored value. -/

private def patchThenCopy : Yul.Block := .ofList [
  run .setimmutable [num 0, str "key", num 42],
  run .datacopy [num 0, op .dataoffset [str "R"], op .datasize [str "R"]]]

#guard (final (exec patchThenCopy creationState)).map (readBytes ·.memory 0 99) == some template

/-! Refusals when reached: no view, an unknown label, an unbound library, a label of another
section, a key this section neither patches nor reads, a label given as a word, and a view
that is not the running code's or is malformed. -/

private def one (o : Opcode) (args : List Expr) : Yul.Block := .ofList [run .pop [op o args]]

#guard refusal (exec (one .datasize [str "R"]) (stateOf creation none)) ==
  some (.opcode .datasize .objectLayoutUnavailable)
#guard refusal (exec (one .datasize [str "unknown"]) creationState) ==
  some (.opcode .datasize (.unknownObject "unknown"))
#guard refusal (exec (one .linkersymbol [str "lib.sol:Missing"]) runtimeState) ==
  some (.opcode .linkersymbol (.unboundLibrary "lib.sol:Missing"))
#guard refusal (exec (one .datasize [str "tag"]) runtimeState) ==
  some (.opcode .datasize (.unknownObject "tag"))
#guard refusal (exec (one .loadimmutable [str "key"]) creationState) ==
  some (.opcode .loadimmutable (.unknownImmutable "key"))
#guard refusal (exec (patchAt 0 1) runtimeState) ==
  some (.opcode .setimmutable (.unknownImmutable "key"))
#guard refusal (exec (one .datasize [num 0]) creationState) ==
  some (.opcode .datasize .objectLayoutUnavailable)
#guard refusal (exec (one .loadimmutable [str "key"])
    (stateOf (patched.set 32 9) (some runtimeView))) ==
  some (.opcode .loadimmutable (.objectViewRejected "the sites of key differ"))
#guard refusal (exec (one .datasize [str "R"])
    (stateOf creation (some { creationView with data := [⟨"tag", 137, [0xaa, 0xbc]⟩] }))) ==
  some (.opcode .datasize (.objectViewRejected "data differs: tag"))
#guard refusal (exec (one .datasize [str "R"])
    (stateOf creation (some { creationView with data := [⟨"tag", 136, [0xf3, 0xaa]⟩] }))) ==
  some (.opcode .datasize (.objectViewRejected "partially overlapping labels"))

end Tests.EvmYul.Objects
