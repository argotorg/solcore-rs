import Solcore.Frontend.SourceCompiler

/-!
# The builtin `panic`

`panic(code)`, which an import of upstream's `std` names, selected, wildcard, plain
(`std.panic`) or namespace, or a user module's relay of it, is Solidity's `Panic(code)` for a
constant code below 256: the Source's panic fault, which the compiled code raises with the reason
the checked operations raise (`SourceCorePanics.reason`), so a run fails with upstream's revert
data (`testRuns`). Two arguments, a use without the import or past a hiding import, a program's
own `panic` beside std's, and a `panic` that a comptime local's run reaches, with the run's panic,
are refused, as upstream refuses them all (`testRefused`). A code that is no such constant is
refused while checking (`panicCodeNotConstant`), and so is a `panic` named as a value
(`panicNotCalled`), where upstream reverts with the word it gets (`testDifferences`). Each case is
a source upstream's pinned checker was probed with (`.upstream/panic-survey/`,
`.upstream/panic-unit/`).
-/

set_option autoImplicit false

namespace Tests.Panic

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- A body that starts with `{` is `main`'s statements, any other the expression it returns. -/
private def workspace (imports declarations : List String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++ imports ++
        declarations ++ [s!"function main(a0: word) returns (word) " ++
          (if body.startsWith "{" then body else s!"\{ return {body}; }")]) }]
  externalLibraries := []
}

/-- `workspace`'s main module beside the modules `modules`. -/
private def workspaceWith (imports declarations : List String) (body : String)
    (modules : List Workspace.RawSourceFile) : Workspace.RawWorkspace :=
  let raw := workspace imports declarations body
  { raw with mainSources := raw.mainSources ++ modules }

private def std : List String := ["import * from std;"]

private def options : SourceCompiler.Options :=
  {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024}

/-- A run's result: the word `main` returns, or the panic code its failure carries. -/
private inductive Result where
  | value (word : Nat)
  | panic (code : UInt8)
  deriving BEq, Repr

/-- The function `main` loaded, checked, compiled and run at each input, or the stage that
refused it. -/
private def runMain (raw : Workspace.RawWorkspace) (inputs : List Nat) :
    IO (Except String (List Result)) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error _ => return .error "load"
  let checked ← match checkLoadedProgram loaded 4096 with
    | .ok checked => pure checked
    | .error _ => return .error "check"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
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
      | .word word => results := results ++ [.value word.val]
      | _ => return .error "value"
    | .ok (.failed reason _) => match SourceCorePanics.code? reason with
      | some code => results := results ++ [.panic code]
      | none => return .error s!"failed with {reason.val}"
    | _ => return .error "run"
  return .ok results

private def expectResults (label : String) (raw : Workspace.RawWorkspace)
    (expected : List Result) : IO Unit := do
  let found ← runMain raw [9, maximum]
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {reprStr expected}, got {reprStr found}"

/-- The checker refuses the workspace with one error that `expected` accepts. -/
private def expectRefused (label : String) (raw : Workspace.RawWorkspace)
    (expected : ProgramCheckError → Bool) : IO Unit :=
  match loadProgram raw with
  | .error errors => throw (IO.userError s!"{label}: not loaded: {reprStr errors}")
  | .ok loaded => match checkLoadedProgram loaded 4096 with
    | .ok _ => throw (IO.userError s!"{label}: accepted")
    | .error [error] => assertTrue (expected error) s!"{label}: refused with {reprStr error}"
    | .error errors => throw (IO.userError s!"{label}: refused with {reprStr errors}")

/-- The load refuses the workspace with one error that `expected` accepts. -/
private def expectNotLoaded (label : String) (raw : Workspace.RawWorkspace)
    (expected : ProgramLoadError → Bool) : IO Unit :=
  match loadProgram raw with
  | .ok _ => throw (IO.userError s!"{label}: loaded")
  | .error [error] => assertTrue (expected error) s!"{label}: not loaded with {reprStr error}"
  | .error errors => throw (IO.userError s!"{label}: not loaded with {reprStr errors}")

/-- The checker accepts the workspace and the compiler refuses it with an error that `expected`
accepts. -/
private def expectNotCompiled (label : String) (raw : Workspace.RawWorkspace)
    (expected : SourceCompiler.CompileError → Bool) : IO Unit :=
  match loadProgram raw with
  | .error errors => throw (IO.userError s!"{label}: not loaded: {reprStr errors}")
  | .ok loaded => match checkLoadedProgram loaded 4096 with
    | .error errors => throw (IO.userError s!"{label}: refused while checking: {reprStr errors}")
    | .ok checked =>
        let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
        match SourceCompiler.compileChecked checked [seed] options with
        | .ok _ => throw (IO.userError s!"{label}: compiled")
        | .error error =>
            assertTrue (expected error) s!"{label}: refused while compiling with {reprStr error}"

private def codeNotConstant : ProgramCheckError → Bool
  | .inference { error := .panicCodeNotConstant _, .. } => true
  | _ => false

private def notCalled : ProgramCheckError → Bool
  | .inference { error := .panicNotCalled _, .. } => true
  | _ => false

/-- A user module that relays std's `panic`. -/
private def relay : Workspace.RawSourceFile :=
  { path := "relaypanic.solc", content := "pragma solcore;\nexport std.{ panic };" }

/-- Upstream accepts P04, P11, Q01, Q02, Q09, Q10, Q11 and Q13, whose reverts its Hull runner
cannot replay; the revert data is `Panic(code)` (`SourceCorePanics.revertData`). -/
private def testRuns : IO Unit := do
  expectResults "P04 panic at 9, called directly"
    (workspace std [] "{ if (a0 == 9) { panic(0x11); } return a0; }") [.panic 0x11, .value maximum]
  expectResults "P11 panic in a function never called"
    (workspace std ["function never() returns (()) { panic(0x01); }"] "a0") [.value 9, .value maximum]
  expectResults "Q01 panic under an alias"
    (workspace ["import { panic as fail } from std;"] [] "{ if (a0 == 9) { fail(0x12); } return a0; }")
    [.panic 0x12, .value maximum]
  expectResults "Q02 panic selected, code 0xff"
    (workspace ["import { panic } from std;"] [] "{ panic(0xff); return a0; }") [.panic 0xff, .panic 0xff]
  expectResults "Q09 a grouped code"
    (workspace std [] "{ if (a0 == 9) { panic((0x11)); } return a0; }") [.panic 0x11, .value maximum]
  expectResults "Q10 a plain import, std.panic"
    (workspace ["import std;"] [] "{ if (a0 == 9) { std.panic(0x11); } return a0; }")
    [.panic 0x11, .value maximum]
  expectResults "Q11 a namespace import, S.panic"
    (workspace ["import * as S from std;"] [] "{ if (a0 == 9) { S.panic(0x11); } return a0; }")
    [.panic 0x11, .value maximum]
  expectResults "Q13 a user module's relay"
    (workspaceWith ["import { panic } from relaypanic;"] [] "{ panic(0x11); return a0; }" [relay])
    [.panic 0x11, .panic 0x11]

/-- Upstream refuses Q06 (`SC0203`), Q07 and Q12 (`SC0101`), Q08 (`SC0409`) and Q16
(`SC0108`). -/
private def testRefused : IO Unit := do
  expectRefused "Q12 a hiding import"
    (workspace ["import * from std hiding { panic };"] []
      "{ if (a0 == 9) { panic(0x11); } return a0; }")
    fun | .inference { error := .noMatchingOverload "panic" _, .. } => true | _ => false
  expectNotLoaded "Q16 a program's own panic beside std's"
    (workspace std ["function panic(x: word) returns (word) { return x; }"] "panic(a0)")
    fun | .imports [.importedNameConflict _ .value "panic"] => true | _ => false
  expectRefused "Q06 two arguments" (workspace std [] "{ panic(1, 2); return a0; }")
    fun | .inference { error := .builtinFunctionArityMismatch .., .. } => true | _ => false
  expectRefused "Q07 no import" (workspace [] [] "{ if (a0 == 9) { panic(0x11); } return a0; }")
    fun | .inference { error := .noMatchingOverload "panic" _, .. } => true | _ => false
  expectNotCompiled "Q08 a panic in a comptime local's run"
    (workspace std ["function boom() returns (word) { panic(0x11); return 1; }"]
      "{ let c: comptime<word> = boom(); return c; }")
    fun | .compilation (.comptimeLocal _ _ (.fault (.panic 0x11))) => true | _ => false

/-- Upstream accepts P12, Q03, Q04, Q05, Q14 and Q15, and reverts with the code it gets. -/
private def testDifferences : IO Unit := do
  expectRefused "Q14 panic as a local's value"
    (workspace std [] "{ let f = panic; if (a0 == 9) { f(0x11); } return a0; }") notCalled
  expectRefused "Q15 panic passed to a function"
    (workspace std ["function apply1(g: function (word) returns (()), x: word) returns (()) { g(x); }"]
      "{ if (a0 == 9) { apply1(panic, 0x11); } return a0; }") notCalled
  expectRefused "P12 panic with the code at the input"
    (workspace std [] "{ if (a0 == 9) { panic(a0); } return a0; }") codeNotConstant
  expectRefused "Q03 a code of 256"
    (workspace std [] "{ if (a0 == 9) { panic(256); } return a0; }") codeNotConstant
  expectRefused "Q04 a code by an expression"
    (workspace std [] "{ if (a0 == 9) { panic(0x10 + 1); } return a0; }") codeNotConstant
  expectRefused "Q05 a negative code"
    (workspace std [] "{ if (a0 == 9) { panic(-1); } return a0; }") codeNotConstant

def run : IO Unit := do
  testRuns
  testRefused
  testDifferences
  IO.println "the builtin panic: upstream's reverts and refusals, and the codes Lean refuses GREEN"

end Tests.Panic
