import Solcore.Frontend.SourceCompiler

/-!
# Comptime locals

A `let` annotated `comptime<T>` at its top marks a local whose value the Rust compiler knows during
staging: Lean reads it at `T`, marks its binder a comptime local and requires it to be
comptime-staged in Lean's own stage analysis (`Syntax.Unchecked.mark`, `TypedBinder.comptimeLocal`,
`SourceCompilationPlan.comptimeLetStageMismatch`), and the compiler runs its initializer once
(`SourceCoreCompiler.stageComptimeLocals`). It takes a constant function's value, a literal, another
comptime local, an operator on literals and a value passed through a comptime parameter, at `word`
and `bool`, also inside a constant function, and it reaches runtime arithmetic and a comptime
parameter, and it takes an ordinary function's call on literals, which Lean's staging defers and the
run computes, as the Rust compiler evaluates it while staged (`testAccepted`). The forms around it
keep their answers (`testUnchanged`).
Both compilers refuse a runtime initializer, a later assignment and a missing initializer
(`testRefused`). The Rust compiler reports `SC0241`, `SC0257` and `SC0409` respectively. Lean runs
out of fuel on the recursive call and faults on the out-of-bounds array read. The Rust compiler
reports a cycle (`SC0410`) and a runtime expression returned as a comptime result (`SC0242`). In
`testAccepted`, a match binder can supply a comptime local's value when it binds a comptime local
or a literal in a pair. Lean runs the accepted cases at 9 and 2^256 − 1. The Rust compiler accepts
the `+` and `==` examples with std and refuses them without it (`SC0207`).
Lean also tests a reverting conversion in a constant function. The Rust compiler cannot resolve
`uint8` here (`SC0103`). In `testDifferences` both compilers accept a match binder for the comptime
parameter in `(p, flag)`. Lean also accepts a comptime local in a tuple and a loop variable that
is never reassigned. The Rust compiler refuses the tuple (`SC0411`) and the loop variable as a
comptime initializer (`SC0409`). See `Tests.StagedCalls` for calls and lambdas.
-/

set_option autoImplicit false

namespace Tests.ComptimeLocals

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

private def same : List Nat := [9, maximum]

/-- A body that starts with `{` is `main`'s statements, any other the expression it returns. -/
private def workspace (declarations : List String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++
        declarations ++ [s!"function main(a0: word) returns (word) " ++
          (if body.startsWith "{" then body else s!"\{ return {body}; }")]) }]
  externalLibraries := []
}

/-- The function `main` loaded, checked, compiled and run at each input, or the stage that
refused it. -/
private def runMain (raw : Workspace.RawWorkspace) (inputs : List Nat) :
    IO (Except String (List Nat)) := do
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

private def expectResults (label : String) (declarations : List String) (body : String)
    (expected : List Nat) : IO Unit := do
  let found ← runMain (workspace declarations body) [9, maximum]
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {reprStr found}"

private def expectRefused (label : String) (declarations : List String) (body : String)
    (stage : String) : IO Unit := do
  let found ← runMain (workspace declarations body) [9]
  assertTrue (match found with | .error refused => refused == stage | .ok _ => false)
    s!"{label}: expected a refusal at {stage}, got {reprStr found}"

/-- A comptime parameter's value, given as a comptime result. -/
private def static : String := "function s(comptime v: word) returns (comptime<word>) { return v; }"

private def constant : String := "function k() returns (comptime<word>) { return 7; }"

private def throughStatic : String := "function k() returns (comptime<word>) { return s(7); }"

private def withLocal : String :=
  "function k() returns (comptime<word>) { let v: word = 0; if (true) { v = 5; } return s(v); }"

/-- Comptime locals that Lean accepts, with their results. -/
private def testAccepted : IO Unit := do
  expectResults "a constant function's value" [constant]
    "{ let c: comptime<word> = k(); return c; }" [7, 7]
  expectResults "added to a runtime word" [constant]
    "{ let c: comptime<word> = k(); return a0 + c; }" [16, 6]
  expectResults "through a comptime parameter" [static, throughStatic]
    "{ let c: comptime<word> = k(); return c; }" [7, 7]
  expectResults "a constant function with a local" [static, withLocal]
    "{ let c: comptime<word> = k(); return c; }" [5, 5]
  expectResults "the comptime emitter's method, small" [static, withLocal]
    "{ let v: comptime<word> = k(); let r: word = (a0 + v) + v; return r; }" [19, 9]
  expectResults "a literal" [] "{ let c: comptime<word> = 7; return c; }" [7, 7]
  expectResults "to a comptime parameter" [static, throughStatic]
    "{ let c: comptime<word> = k(); return s(c); }" [7, 7]
  expectResults "from a comptime local" [constant]
    "{ let c: comptime<word> = k(); let d: comptime<word> = c; return d; }" [7, 7]
  expectResults "from a comptime parameter's call" [static]
    "{ let c: comptime<word> = s(7); return c; }" [7, 7]
  expectResults "from an operator on literals" [] "{ let c: comptime<word> = 3 + 4; return c; }"
    [7, 7]
  expectResults "at bool" [] "{ let c: comptime<bool> = true; if (c) { return 1; } return 2; }" [1, 1]
  expectResults "in a constant function" [static,
      "function k() returns (comptime<word>) { let v: comptime<word> = 5; return s(v); }"]
    "k()" [5, 5]
  expectResults "from a word local of a comptime call" [constant]
    "{ let w: word = k(); let c: comptime<word> = w; return c; }" [7, 7]
  expectResults "in a runtime branch" [constant]
    "{ let c: comptime<word> = k(); if (a0 == 9) { return c; } return 0; }" [7, 0]
  expectResults "an ordinary function's call on literals"
    ["function r(x: word) returns (word) { return x; }"]
    "{ let c: comptime<word> = r(7); return c; }" [7, 7]
  expectResults "from a match binder over a comptime local's part" []
    ("{ let p: comptime<word> = 7; match (p, a0) { case (a, b) { let c: comptime<word> = a; " ++
      "return primAddWord(c, b); } } }") [16, 6]
  expectResults "from a match binder over a literal's part" []
    "{ match (7, a0) { case (a, b) { let c: comptime<word> = a; return primAddWord(c, b); } } }"
    [16, 6]

/-- The forms around a comptime local, as Lean read them before. -/
private def testUnchanged : IO Unit := do
  expectResults "a constant function's value, returned" [constant] "k()" [7, 7]
  expectResults "a constant function's value at a word local" [constant]
    "{ let c: word = k(); return c; }" [7, 7]
  expectResults "a literal to a comptime parameter" [static] "s(7)" [7, 7]
  expectResults "a word local of a comptime call to a comptime parameter" [static, throughStatic]
    "{ let c: word = k(); return s(c); }" [7, 7]
  -- Lean's own: a constant function's call at a `word` local is not run while compiling, so a
  -- branch never taken holds it.
  expectResults "a constant function's conversion that reverts, at a word local"
    ["function k() returns (comptime<word>) { let u: uint8 = uint8(300); return 1; }"]
    "{ if (a0 == 9) { return 1; } if (a0 == 0) { let c: word = k(); return c; } return 2; }"
    [1, 2]

/-- The forms the Rust compiler refuses. -/
private def testRefused : IO Unit := do
  expectRefused "a runtime initializer" [] "{ let c: comptime<word> = a0; return c; }" "compile"
  expectRefused "a later runtime assignment" [constant]
    "{ let c: comptime<word> = k(); c = a0; return c; }" "compile"
  expectRefused "no initializer" [] "{ let c: comptime<word>; return 0; }" "compile"
  expectRefused "a runtime argument to a comptime parameter" [static] "s(a0)" "compile"
  expectRefused "comptime<T> as a parameter type"
    ["function f(x: comptime<word>) returns (word) { return x; }"] "f(7)" "load"
  -- C01 gives `SC0410` in the Rust compiler because the calls form a cycle. Lean runs out of fuel.
  expectRefused "a constant function's call that never finishes"
    ["function k() returns (comptime<word>) { return k(); }"]
    "{ let c: comptime<word> = k(); return c; }" "compile"
  -- The Rust compiler cannot resolve `uint8` here (`SC0103`). Lean faults on the conversion.
  expectRefused "a constant function's conversion that reverts"
    ["function k() returns (comptime<word>) { let u: uint8 = uint8(300); return 1; }"]
    "{ let c: comptime<word> = k(); return c; }" "compile"
  -- In F04 a function with a comptime result returns a runtime expression. The Rust compiler
  -- reports `SC0242`. Lean faults.
  expectRefused "a constant function's read outside its memory array"
    ["import * from std;",
      ("function k() returns (comptime<word>) { let a: word[] = new word[](1); let i: word = 5; " ++
        "return a[i]; }")]
    "{ let c: comptime<word> = k(); return c; }" "compile"

/-- A match binder, a loop header's binder and a comptime local in a tuple. -/
private def testDifferences : IO Unit := do
  -- The Rust compiler specializes the comptime parameter in M01, as in K46.
  expectResults "from a match binder over a comptime parameter's part"
    [("function f(comptime p: word, flag: word) returns (word) { match (p, flag) { case (a, b) { " ++
      "let c: comptime<word> = a; return primAddWord(c, b); } } }")] "f(7, a0)" [16, 6]
  -- The Rust compiler treats the loop header's binder in M04 as runtime (`SC0409`).
  expectResults "from a loop header's binder never assigned" ["import * from std;"]
    ("{ let s: word = 0; for (let k: word = 5; s < 5; s = s + 1) { let c: comptime<word> = k; " ++
      "s = s + c; } return s; }") [6, 6]
  -- The Rust compiler's Hull lowering cannot represent `pair(comptime word, word)` (`SC0411`);
  -- Lean's local holds a `word`.
  expectResults "in a tuple" [constant]
    ("{ let c: comptime<word> = k(); let p: (word, word) = (c, a0); " ++
      "match (p) { case (x, y) { return x; } } }") [7, 7]

def run : IO Unit := do
  testAccepted
  testUnchanged
  testRefused
  testDifferences
  IO.println "comptime locals: forms, refusals, results and differences GREEN"

end Tests.ComptimeLocals
