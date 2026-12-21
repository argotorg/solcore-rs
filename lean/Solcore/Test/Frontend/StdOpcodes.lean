import Solcore.Frontend.SourceCompiler

/-!
# `std.opcodes` imports

Lean loads `std.opcodes` and binds its 81 functions through selected, aliased, wildcard and hiding
imports. It treats the 26 pure functions as builtins and refuses the other 55 where they are used.
Lean runs the accepted cases at 9 and 2^256 − 1. The Rust compiler accepts the calls to `mload` and
`tobool` that Lean refuses. With just the opcode imports, Lean accepts `>>` and `%` and the Rust
compiler rejects both (`SC0207`). Lean accepts `primAddWord` as a function argument, which the Rust
compiler refuses (`SC0422`). In Lean the other std imports in `testBesideStandardModules` leave the
opcode names in scope. A plain import's last component or full path and a namespace import's alias
qualify the module's functions (`testQualified`). `testOperators` covers operators beside imported
names. A user module can re-export functions from `std.opcodes` for another module to call
(`testRelayed`). The Rust compiler's primitive `primAddWord` is the builtin `add` wherever no local,
declaration or import takes its name (`testPrimAddWord`).
-/

set_option autoImplicit false

namespace Tests.StdOpcodes

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

private def library : String := String.intercalate "\n" [
  "pragma solcore;",
  "export { add, f };",
  "function add(x: word, y: word) returns (word) { return y; }",
  "function f(x: word) returns (word) { return x; }"]

private def workspace (imports declarations : List String) (body : String)
    (modules : List Workspace.RawSourceFile := []) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++ imports ++
        declarations ++ [s!"function main(a0: word) returns (word) \{ return {body}; }"]) },
    { path := "lib.solc", content := library }] ++ modules
  externalLibraries := []
}

/-- The function `main` loaded, checked, compiled and run at each input, or the stage that
refused it. -/
private def runMain (raw : Workspace.RawWorkspace) (inputs : List Nat) : IO (Except String (List Nat)) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error _ => return .error "load"
  let checked ← match checkLoadedProgram loaded 4096 with
    | .ok checked => pure checked
    | .error _ => return .error "check"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let options : SourceCompiler.Options :=
    {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024}
  let compiled ← match SourceCompiler.compileChecked checked [seed] options with
    | .ok compiled => pure compiled
    | .error _ => return .error "compile"
  let key ← match compiled.keys with
    | [key] => pure key
    | _ => return .error "keys"
  let artifact ← compiled.open
  let bootstrap ← artifact.bootstrap
  let session ← match bootstrap.resume 1000000 with
    | .ready session => pure session
    | _ => return .error "boot"
  let mut results := []
  for input in inputs do
    match ← session.run key [.word (Core.Word.ofNatModulo input)]
        {inputValidationFuel := 4096, outputValidationFuel := 4096, executionFuel := 1000000} with
    | .ok (.succeeded completion) => match completion.value with
      | .word word => results := results ++ [word.val]
      | _ => return .error "value"
    | _ => return .error "run"
  return .ok results

private def expectResults (label : String) (imports declarations : List String) (body : String)
    (expected : List Nat) (modules : List Workspace.RawSourceFile := []) : IO Unit := do
  let found ← runMain (workspace imports declarations body modules) [9, maximum]
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {reprStr found}"

private def expectRefused (label : String) (imports declarations : List String) (body : String)
    (stage : String) : IO Unit := do
  let found ← runMain (workspace imports declarations body) [9]
  assertTrue (match found with | .error refused => refused == stage | .ok _ => false)
    s!"{label}: expected a refusal at {stage}, got {reprStr found}"

private def localDiv : String := "function div(x: word, y: word) returns (word) { return x; }"

private def apply : String :=
  "function apply(g: function (word, word) returns (word), x: word) returns (word) { return g(x, 4); }"

/-- Forms the Rust compiler accepts, with its results at 9 and 2^256 − 1. -/
private def testAccepted : IO Unit := do
  let quarter := [2, maximum / 4]
  expectResults "selected" ["import { div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "aliased" ["import { div as sc_div } from std.opcodes;"] [] "sc_div(a0, 4)" quarter
  expectResults "wildcard" ["import * from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "wildcard hiding one, another used" ["import * from std.opcodes hiding { div };"] []
    "mod(a0, 4)" [1, 3]
  expectResults "wildcard hiding one, a local of it" ["import * from std.opcodes hiding { div };"]
    [localDiv] "div(a0, 4)" [9, maximum]
  expectResults "an alias, a local of the original name"
    ["import { div as sc_div } from std.opcodes;"] [localDiv] "sc_div(div(a0, 4), 2)"
    [4, maximum / 2]
  expectResults "an effectful function imported, unused" ["import { mload } from std.opcodes;"] []
    "a0" [9, maximum]
  expectResults "a wildcard, nothing used" ["import * from std.opcodes;"] [] "a0" [9, maximum]
  expectResults "the same item in two imports"
    ["import { div } from std.opcodes;", "import { div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "one alias in two imports, the first kept"
    ["import { div as h } from std.opcodes;", "import { mod as h } from std.opcodes;"] []
    "h(a0, 4)" quarter
  expectResults "a wildcard, then an alias of another function"
    ["import * from std.opcodes;", "import { mod as div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "an effectful and a pure function, the pure used"
    ["import { mload, div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "an aliased opcode as a function value"
    ["import { div as sc_div } from std.opcodes;"] [apply] "apply(sc_div, a0)" quarter
  expectResults "a wildcard opcode as a function value" ["import * from std.opcodes;"] [apply]
    "apply(shr, a0)" [0, 0]

/-- Forms Lean refuses at load time or where the name is used. -/
private def testRefused : IO Unit := do
  expectRefused "an alias, the original used" ["import { div as sc_div } from std.opcodes;"] []
    "div(a0, 4)" "check"
  expectRefused "a wildcard hiding one, it used" ["import * from std.opcodes hiding { div };"] []
    "div(a0, 4)" "check"
  expectRefused "a wildcard and a local of an export" ["import * from std.opcodes;"] [localDiv]
    "div(a0, 4)" "load"
  expectRefused "a wildcard and a local named like an effectful export"
    ["import * from std.opcodes;"] ["function mload(x: word) returns (word) { return x; }"] "a0"
    "load"
  expectRefused "a selected function and a local of its name" ["import { div } from std.opcodes;"]
    [localDiv] "div(a0, 4)" "load"
  expectRefused "an unknown item" ["import { nosuch } from std.opcodes;"] [] "a0" "load"
  expectRefused "an unknown hidden item" ["import * from std.opcodes hiding { nosuch };"] [] "a0"
    "load"
  expectRefused "an effectful function used" ["import { mload } from std.opcodes;"] [] "mload(a0)"
    "check"
  expectRefused "one item twice" ["import { div, div } from std.opcodes;"] [] "div(a0, 4)" "load"
  expectRefused "one item and its alias" ["import { div, div as d } from std.opcodes;"] []
    "d(div(a0, 4), 2)" "load"
  expectRefused "one alias twice" ["import { div as h, mod as h } from std.opcodes;"] []
    "h(a0, 4)" "load"
  expectRefused "one name from std.opcodes and a user module"
    ["import { add } from std.opcodes;", "import { add } from lib;"] [] "a0" "load"
  expectRefused "the same, used" ["import { add } from std.opcodes;", "import { add } from lib;"] []
    "add(a0, 4)" "load"
  expectRefused "two wildcards sharing a name" ["import * from std.opcodes;", "import * from lib;"] []
    "a0" "load"
  expectRefused "a plain import and a local of its qualifier" ["import std.opcodes;"]
    ["function opcodes(x: word) returns (word) { return x; }"] "opcodes(a0)" "load"
  expectRefused "a plain import, a bare call" ["import std.opcodes;"] [] "div(a0, 4)" "check"
  expectRefused "no import, a qualified call" [] [] "std.opcodes.div(a0, 4)" "check"
  expectRefused "std and std.opcodes wildcards, nothing used"
    ["import * from std;", "import * from std.opcodes;"] [] "a0" "load"

/-- As in the Rust compiler, `<` and `!` call the `lt` and `not` in scope. With `lt` from
`std.opcodes`, `<` fails in a condition that expects a bool. The imported `not` rejects a bool and
gives the Rust compiler's results on a word. Lean uses its builtins for `>>` and `%`. The Rust
compiler needs the `Shr` and `Mod` implementations from std here. Both compilers treat `&&` and
`||` as builtins. -/
private def testOperators : IO Unit := do
  expectRefused "< beside a selected lt" ["import { lt } from std.opcodes;"] []
    "(a0 < 10) ? 1 : 0" "check"
  expectRefused "< beside a wildcard" ["import * from std.opcodes;"] [] "(a0 < 10) ? 1 : 0" "check"
  expectRefused "! in a condition beside a selected not" ["import { not } from std.opcodes;"] []
    "(!(a0 == 9)) ? 1 : 0" "check"
  expectResults "! on a word beside a selected not" ["import { not } from std.opcodes;"] [] "!a0"
    [maximum - 9, 0]
  expectResults "!! on a word" ["import { not } from std.opcodes;"] [] "!!a0" [9, maximum]
  expectResults "! on a word as an argument" ["import * from std.opcodes;"] [] "add(!a0, 1)"
    [maximum - 8, 1]
  expectResults ">> beside a selected shr" ["import { shr } from std.opcodes;"] [] "a0 >> 2"
    [2, maximum / 4]
  expectResults "% beside a selected mod" ["import { mod } from std.opcodes;"] [] "a0 % 4" [1, 3]
  expectResults "&& and || beside selected and and or" ["import { and, or } from std.opcodes;"] []
    "((true && true) || false) ? 1 : 0" [1, 1]

/-- Names past an import of std's other modules, which bind none: a function of `std.opcodes`,
Lean's operators and the twelve types' conversions, with the Rust compiler's results. A function std
exports is refused where it is used, as Lean has none of std's declarations. -/
private def testBesideStandardModules : IO Unit := do
  let quarter := [2, maximum / 4]
  expectResults "a std wildcard, a std.opcodes function used"
    ["import * from std;", "import { div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "a std.dispatch wildcard, a std.opcodes function used"
    ["import * from std.dispatch;", "import { div } from std.opcodes;"] [] "div(a0, 4)" quarter
  expectResults "std, std.opcodes hiding the ten it shares"
    ["import * from std;",
      "import * from std.opcodes hiding { addmod, address, and, byte, gt, " ++
        "log1, lt, mulmod, not, or };"]
    [] "div(a0, 4)" quarter
  expectResults "std hiding not, not from std.opcodes"
    ["import * from std hiding { not };", "import { not } from std.opcodes;"] [] "not(a0)"
    [maximum - 9, 0]
  expectResults "< beside std" ["import * from std;"] [] "(a0 < 10) ? 1 : 0" [1, 0]
  expectResults "<< beside std" ["import * from std;"] [] "a0 << 2" [36, maximum - 3]
  expectResults "! beside std" ["import * from std;"] [] "(!false) ? 1 : 0" [1, 1]
  expectResults "uint256 and Typedef.rep beside std" ["import * from std;"] []
    "Typedef.rep(uint256(a0))" [9, maximum]
  expectRefused "a function std exports, used" ["import * from std;"] [] "tobool(a0) ? 1 : 0"
    "check"

/-- As in the Rust compiler, `opcodes` and `std.opcodes` after a plain import and a namespace
import's alias qualify the 26 pure functions in calls and as values. Lean refuses an effectful
function where it is used, an unknown name, a wrong arity and a qualifier no import of
`std.opcodes` gives. -/
private def testQualified : IO Unit := do
  let quarter := [2, maximum / 4]
  expectResults "a plain import, a qualified call" ["import std.opcodes;"] [] "opcodes.div(a0, 4)"
    quarter
  expectResults "a plain import, a fully qualified call" ["import std.opcodes;"] []
    "std.opcodes.div(a0, 4)" quarter
  expectResults "a qualified opcode as a function value" ["import std.opcodes;"] [apply]
    "apply(opcodes.sub, a0)" [5, maximum - 4]
  expectResults "a fully qualified opcode as a function value" ["import std.opcodes;"] [apply]
    "apply(std.opcodes.sub, a0)" [5, maximum - 4]
  expectResults "a namespace import's alias" ["import * as O from std.opcodes;"] [] "O.div(a0, 4)"
    quarter
  expectResults "nested qualified calls" ["import std.opcodes;"] []
    "opcodes.div(opcodes.add(a0, 3), 4)" [3, 0]
  expectResults "plain and selected imports, both used"
    ["import std.opcodes;", "import { div } from std.opcodes;"] [] "opcodes.div(div(a0, 2), 2)"
    quarter
  expectResults "a plain import and a local div, both used" ["import std.opcodes;"] [localDiv]
    "opcodes.div(div(a0, 4), 2)" [4, maximum / 2]
  expectResults "a qualified ternary" ["import std.opcodes;"] [] "opcodes.addmod(a0, 1, 5)" [0, 1]
  expectResults "a qualified comparison" ["import std.opcodes;"] [] "opcodes.lt(a0, 10)" [1, 0]
  expectResults "plain imports of std.opcodes and lib" ["import std.opcodes;", "import lib;"] []
    "lib.f(opcodes.div(a0, 4))" quarter
  expectRefused "an effectful function, qualified" ["import std.opcodes;"] [] "opcodes.mload(a0)"
    "check"
  expectRefused "an effectful function under an alias" ["import * as O from std.opcodes;"] []
    "O.mload(a0)" "check"
  expectRefused "an unknown name, qualified" ["import std.opcodes;"] [] "opcodes.nosuch(a0)" "check"
  expectRefused "a wrong arity, qualified" ["import std.opcodes;"] [] "opcodes.div(a0)" "check"
  expectRefused "a plain import of std, std.opcodes qualified" ["import std;"] []
    "std.opcodes.div(a0, 4)" "check"
  expectRefused "no import, a qualified call" [] [] "opcodes.div(a0, 4)" "check"

/-- `primAddWord`, the Rust compiler's builtin term for word addition: in scope with no import and
beside std and `std.opcodes`, below a program's own function of its name, whatever its type, and an
import that binds the name, and refused at a wrong arity or type. As a value it is the builtin,
which the Rust compiler's checker types and its Hull lowering refuses (`SC0422`). An `Add<word>`
implementation using `primAddWord` runs in generic code, as in the Rust compiler's Hull. Lean
refuses a concrete `+` beside it (`OperatorImplementations`). -/
private def testPrimAddWord : IO Unit := do
  expectResults "no import" [] [] "primAddWord(a0, 1)" [10, 0]
  expectResults "literal operands" [] [] "primAddWord(1, 2)" [3, 3]
  expectResults "a std wildcard" ["import * from std;"] [] "primAddWord(a0, 1)" [10, 0]
  expectResults "a std.opcodes wildcard" ["import * from std.opcodes;"] [] "primAddWord(a0, 1)"
    [10, 0]
  expectResults "a program's own primAddWord" []
    ["function primAddWord(x: word, y: word) returns (word) { return x; }"] "primAddWord(a0, 1)"
    [9, maximum]
  expectResults "a program's own primAddWord of another type" []
    ["function primAddWord(x: bool) returns (word) { return 5; }"] "primAddWord(true)" [5, 5]
  expectResults "an import binding the name" ["import { sub as primAddWord } from std.opcodes;"] []
    "primAddWord(a0, 1)" [8, maximum - 1]
  expectResults "Add at word through primAddWord in generic code, as in the Rust compiler's Hull" []
    ["trait Add<t> { function add(l: t, r: t) returns (t); }",
      "impl Add<word> { function add(l: word, r: word) returns (word) " ++
        "{ return primAddWord(l, r); } }",
      "function twice<t>(x: t) returns (t) where t: Add { return x + x; }"]
    "twice(a0)" [18, maximum - 1]
  expectResults "a value" [] [apply] "apply(primAddWord, a0)" [13, 3]
  expectRefused "a wrong arity" [] [] "primAddWord(a0)" "check"
  expectRefused "a bool operand" [] [] "primAddWord(true, a0)" "check"
  expectRefused "a uint256 operand" ["import * from std;"] [] "primAddWord(uint256(a0), a0)" "check"

/-- A user module that re-exports `std.opcodes`' `div`, and one that relays that module's. -/
private def relays : List Workspace.RawSourceFile := [
  { path := "relaystd.solc", content := "pragma solcore;\nexport std.opcodes.{ div };" },
  { path := "relaywild.solc", content := "pragma solcore;\nexport std.opcodes.*;" },
  { path := "relaytwice.solc", content := "pragma solcore;\nexport relaystd.{ div };" }]

/-- `std.opcodes`' functions that a user module re-exports run as the builtins at the importer,
selected, through a relay of the relay, through a wildcard and named qualified, as the Rust compiler
runs them. -/
private def testRelayed : IO Unit := do
  let quarter := [2, maximum / 4]
  expectResults "a relay's re-export" ["import { div } from relaystd;"] [] "div(a0, 4)" quarter
    relays
  expectResults "a relay of a relay" ["import { div } from relaytwice;"] [] "div(a0, 4)" quarter
    relays
  expectResults "a relay's wildcard through a wildcard import" ["import * from relaywild;"] []
    "div(a0, 4)" quarter relays
  expectResults "a relay's function, qualified" ["import relaystd;"] [] "relaystd.div(a0, 4)"
    quarter relays

def run : IO Unit := do
  testAccepted
  testRefused
  testBesideStandardModules
  testQualified
  testOperators
  testPrimAddWord
  testRelayed
  IO.println "std.opcodes and std imports, operators: forms and results GREEN"

end Tests.StdOpcodes
