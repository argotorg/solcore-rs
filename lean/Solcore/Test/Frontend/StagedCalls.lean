import Solcore.Frontend.SourceCompiler

/-!
# Staged calls at comptime locals

A comptime local takes a deferred initializer, such as an ordinary function's call or a lambda, as
upstream's checker does (`Staging.letRequestedStage`), and the compiler runs that initializer once
while compiling (`SourceCoreCompiler.stageComptimeLocals`): its run refuses the program when it
reads a value not known while compiling, faults or runs out of fuel. Each case is proposal 5's
probe `Kxx`, a source upstream's pinned checker was probed with, and an accepted one runs at 9 and
2^256 − 1 with the results upstream's checked Hull gives (`testAccepted`, `testRefused`,
`testUnchanged`), but for the differences below.

The differences from upstream (`testDifferences`):
- K09, K41, K42 and K07 are accepted where upstream refuses: upstream's evaluator does not run a
  loop (K09, `SC0411`), its closure lowering cannot hold a comptime capture (K41, `SC0411`), a
  comptime parameter is a runtime value in Lean (K42, `SC0411`), and the staging fuel is Lean's own,
  in Core steps, past upstream's depth of 128 (K07, `SC0410`).
- K26, 16,383 calls past upstream's 8,192 (`SC0410`), is not pinned: its run takes about 2,000,000
  Core steps, past the default staging fuel, and the run's machine, whose store keeps each call's
  frame, takes hours for them. For the same reason K25 runs at 511 calls in place of its 4,095, and
  K08 within 30,000 steps.
- K40 is refused where upstream accepts: the run reads the runtime local its lambda captures.
- K24 and K44 would compile and revert at runtime where upstream refuses them (`SC0411`), once std
  mode and `panic` exist; Lean refuses them now while checking, as it refuses K23, K43 and K22,
  which upstream accepts with 200, since std's `checkedIntegerWord` is not Lean's yet
  (`noMatchingOverload`).
- K17, a deferred argument at a comptime parameter, is not included: the call guard still refuses
  it (`comptimeArgumentStageMismatch`), where upstream accepts it with 3.
- K21 is refused as before, apart from its comptime local: Lean's staging defers a builtin's call, so
  `integerAdd` at `integer` in a function that is not constant is refused (`stagedExpressionType`),
  where upstream accepts it with 42.
- K46, a comptime parameter in runtime code with no comptime local, is accepted as before, where
  upstream refuses it (`SC0411`), as it refuses K42.
- M05, a deferred initializer that reads a match binder, is refused as before: the run does not hold
  a binder that no `let` introduces (`StagedRunGap.unheldBinder`), where upstream accepts it with 16
  and 6.

Besides the probes' calls and lambdas, the run takes the other initializers Lean's staging defers:
a method call (`Tests.TraitMethodCalls`' U03), a constructor of compile-time values (D01) and a
builtin's call (D02), each at upstream's result.
-/

set_option autoImplicit false

namespace Tests.StagedCalls

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- One program: `main` after the imports and the other declarations. A body that starts with `{`
is `main`'s statements, any other the expression it returns. -/
private def workspace (imports : String) (declarations : List String) (body : String) :
    Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;", imports] ++
        declarations ++ [s!"function main(a0: word) returns (word) " ++
          (if body.startsWith "{" then body else s!"\{ return {body}; }")]) }]
  externalLibraries := []
}

/-- The stage that refused a program, with a staged run's reason. -/
private def compileStage : SourceCompiler.CompileError → String
  | .compilation (.comptimeLocal _ _ failure) => match failure with
    | .readsRuntime _ => "staging: reads a runtime value"
    | .fault _ => "staging: faults"
    | .reverts _ => "staging: reverts"
    | .outOfFuel _ => "staging: out of fuel"
    | .notRun .method => "staging: not run, a method"
    | .notRun (.unheldBinder _) => "staging: not run, an unheld binder"
    | .notRun (.slice detail) => s!"staging: not run, a slice: {detail}"
  | .compilation (.planEvidence _) => "plan"
  | _ => "compile"

/-- The function `main` loaded, checked, compiled and run at 9 and 2^256 − 1, or the stage that
refused it. -/
private def runMain (raw : Workspace.RawWorkspace) (stagingFuel : Nat) :
    IO (Except String (List Nat)) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error _ => return .error "load"
  let checked ← match checkLoadedProgram loaded 4096 with
    | .ok checked => pure checked
    | .error _ => return .error "check"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let options : SourceCompiler.Options :=
    {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024, stagingFuel}
  let compiled ← match SourceCompiler.compileChecked checked [seed] options with
    | .ok compiled => pure compiled
    | .error error => return .error (compileStage error)
  let key ← match compiled.keys with
    | [key] => pure key
    | _ => return .error "keys"
  let artifact ← compiled.open
  let bootstrap ← artifact.bootstrap
  let session ← match bootstrap.resume 1000000 with
    | .ready session => pure session
    | _ => return .error "boot"
  let mut results := []
  for input in [9, maximum] do
    match ← session.run key [.word (Core.Word.ofNatModulo input)]
        {inputValidationFuel := 4096, outputValidationFuel := 4096, executionFuel := 10000000} with
    | .ok (.succeeded completion) => match completion.value with
      | .word word => results := results ++ [word.val]
      | _ => return .error "value"
    | _ => return .error "run"
  return .ok results

private def expectResults (label imports : String) (declarations : List String) (body : String)
    (expected : List Nat) (stagingFuel : Nat := 1000000) : IO Unit := do
  let found ← runMain (workspace imports declarations body) stagingFuel
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {reprStr found}"

private def expectRefused (label imports : String) (declarations : List String) (body : String)
    (stage : String) (stagingFuel : Nat := 1000000) : IO Unit := do
  let found ← runMain (workspace imports declarations body) stagingFuel
  assertTrue (match found with | .error refused => refused == stage | .ok _ => false)
    s!"{label}: expected a refusal at {stage}, got {reprStr found}"

private def std : String := "import * from std;"
private def r : String := "function r(x: word) returns (word) { return x; }"
private def inc : String := "function inc(x: word) returns (word) { return primAddWord(x, 1); }"
private def static : String := "function s(comptime v: word) returns (comptime<word>) { return v; }"
private def down : String :=
  "function down(n: word) returns (word) { if (n == 0) { return 0; } return down(n - 1) + 1; }"
private def helper : String :=
  "function helper(comptime x: integer) returns (word) { return wordFromInteger(x); }"
private def s2 : String :=
  "function s2(comptime v: word) returns (word) { let c: comptime<word> = r(v); return c; }"

/-- f0(x) = x and f_k(x) = f_{k−1}(f_{k−1}(x)) past a guard on x: 2^(n+1) − 1 calls from f_n(1). -/
private def doubling (n : Nat) : List String :=
  "function f0(x: word) returns (word) { return x; }" ::
    (List.range n).map fun index =>
      let k := index + 1
      s!"function f{k}(x: word) returns (word) \{ if (x == 0) \{ return 0; } " ++
        s!"return f{k - 1}(f{k - 1}(x)); }"

/-- The comptime locals upstream accepts, with its results. -/
private def testAccepted : IO Unit := do
  expectResults "K01 an ordinary call" "" [r] "{ let c: comptime<word> = r(7); return c; }" [7, 7]
  expectResults "K02 an ordinary call that computes" "" [inc]
    "{ let c: comptime<word> = inc(41); return primAddWord(c, a0); }" [51, 41]
  expectResults "K03 nested ordinary calls" ""
    [inc, "function twice(x: word) returns (word) { return inc(inc(x)); }"]
    "{ let c: comptime<word> = twice(5); return c; }" [7, 7]
  expectResults "K04 a callee with a local, an if and an assignment" std
    ["function pick(x: word) returns (word) { let y: word = x; if (x == 3) { y = 10; } return y; }"]
    "{ let c: comptime<word> = pick(3); return c; }" [10, 10]
  expectResults "K05 a recursion to a base case" std [down]
    "{ let c: comptime<word> = down(3); return c; }" [3, 3]
  expectResults "K06 the recursion 100 deep" std [down]
    "{ let c: comptime<word> = down(100); return c; }" [100, 100]
  expectResults "K10 += in the callee" std
    ["function bump(x: word) returns (word) { let y: word = x; y += 1; return y; }"]
    "{ let c: comptime<word> = bump(4); return c; }" [5, 5]
  expectResults "K14 a lambda, called at a0" "" []
    ("{ let f: comptime<function (word) returns (word)> = lam (x: word) -> word { return x; }; " ++
      "return f(a0); }") [9, maximum]
  expectResults "K15 a lambda's call" ""  []
    ("{ let f = lam (x: word) -> word { return primAddWord(x, 1); }; " ++
      "let c: comptime<word> = f(6); return c; }") [7, 7]
  expectResults "K16 a function's name, called at a0" "" [r]
    "{ let g: comptime<function (word) returns (word)> = r; return g(a0); }" [9, maximum]
  expectResults "K18 a comptime local of a call, at a comptime parameter" "" [r, static]
    "{ let c: comptime<word> = r(3); return s(c); }" [3, 3]
  expectResults "K19 a comptime integer parameter" "" [helper]
    "{ let c: comptime<word> = helper(5); return c; }" [5, 5]
  -- Upstream's K25 makes 4,095 calls, which the run's machine takes minutes for; upstream accepts
  -- these 511 too.
  expectResults "K25 at 511 calls" std (doubling 8)
    "{ let c: comptime<word> = f8(1); return c; }" [1, 1]
  expectResults "K27 in a generic function" "" [r,
      "function gen<t>(x: t) returns (word) { let c: comptime<word> = r(7); return c; }"]
    "gen(a0)" [7, 7]
  expectResults "K28 a constructor matched in the callee" "" ["enum Color { Red, Green }",
      ("function code(c: Color) returns (word) { match (c) { case Color.Red { return 1; } " ++
        "case Color.Green { return 2; } } }")]
    "{ let c: comptime<word> = code(Color.Green); return c; }" [2, 2]
  expectResults "K29 std.opcodes' add(3, 4)" "import { add } from std.opcodes;" []
    "{ let c: comptime<word> = add(3, 4); return c; }" [7, 7]
  expectResults "K30 a generic callee" ""
    ["function idg<t>(x: t) returns (t) { return x; }"]
    "{ let c: comptime<word> = idg(7); return c; }" [7, 7]
  expectResults "K31 a call of a comptime local" "" [inc]
    "{ let a: comptime<word> = 3; let b: comptime<word> = inc(a); return b; }" [4, 4]
  expectResults "K34 a comptime local reading its comptime parameter" "" [r, s2] "s2(3)" [3, 3]
  expectResults "K35 s2(3) + s2(4)" "" [r, s2] "primAddWord(s2(3), s2(4))" [7, 7]
  expectResults "D01 a constructor of compile-time values" "" ["enum Color { Red, Green }",
      ("function code(c: Color) returns (word) { match (c) { case Color.Red { return 1; } " ++
        "case Color.Green { return 2; } } }")]
    "{ let c: comptime<Color> = Color.Green; return code(c); }" [2, 2]
  expectResults "D02 a builtin's call" "" []
    "{ let c: comptime<word> = wordFromInteger(5); return c; }" [5, 5]
  expectResults "K37 in a loop's body" std [r]
    ("{ let s: word = 0; for (let i: word = 0; i < 3; i = i + 1) { " ++
      "let c: comptime<word> = r(7); s = s + c; } return s + a0; }") [30, 20]

/-- The comptime locals upstream refuses, as Lean refuses them. -/
private def testRefused : IO Unit := do
  -- Upstream: `SC0410`, the recursive calls form a cycle. The run never finishes; 30,000 steps show
  -- it, where the default's 1,000,000 take the run's machine about an hour.
  expectRefused "K08 a recursion repeating its argument" ""
    ["function spin(n: word) returns (word) { return spin(n); }"]
    "{ let c: comptime<word> = spin(1); return c; }" "staging: out of fuel" (stagingFuel := 30000)
  -- Upstream: `SC0409`, bound to a runtime expression.
  expectRefused "K11 a runtime argument" "" [r]
    "{ let c: comptime<word> = r(a0); return c; }" "staging: reads a runtime value"
  -- Upstream: `SC0240`; Lean's call guard.
  expectRefused "K36 s2(a0)" "" [r, s2] "s2(a0)" "plan"

/-- The forms around a comptime local, as Lean read them before. -/
private def testUnchanged : IO Unit := do
  -- Upstream: `SC0409`; std.opcodes' `revert_`, `mstore` and `mload` are not Lean's.
  expectRefused "K12 revert_ in the callee" "import { revert_ } from std.opcodes;"
    ["function boom(x: word) returns (word) { revert_(0, 0); return x; }"]
    "{ let c: comptime<word> = boom(1); return c; }" "check"
  expectRefused "K13 mstore and mload in the callee" "import { mstore, mload } from std.opcodes;"
    ["function viaMemory(x: word) returns (word) { mstore(0, x); return mload(0); }"]
    "{ let c: comptime<word> = viaMemory(5); return c; }" "check"
  expectResults "K20 helper(5) outside a comptime local" "" [helper] "helper(5)" [5, 5]
  expectResults "K32 a constant function's call" ""
    ["function k() returns (comptime<word>) { return 7; }"]
    "{ let c: comptime<word> = k(); return c; }" [7, 7]
  expectResults "K33 an ordinary call at a word local" "" [r]
    "{ let c: word = r(7); return c; }" [7, 7]
  expectResults "K38 a recursion at a word local" std [down]
    "{ let c: word = down(3); return c; }" [3, 3]
  -- Upstream: `SC0411`, the comptime parameter `n` is left in runtime code, as K42's.
  expectResults "K46 a comptime and a runtime parameter, no comptime local" ""
    ["function g(comptime n: word, x: word) returns (word) { return primAddWord(n, x); }"]
    "g(3, a0)" [12, 2]
  expectResults "K47 a comptime parameter alone, no comptime local" ""
    ["function g2(comptime n: word) returns (word) { return primAddWord(n, 1); }"]
    "primAddWord(g2(3), a0)" [13, 3]
  -- Upstream accepts K22 with 200 and refuses K23 (`SC0409`), K24 and K43 (`SC0411`).
  for (label, body) in [("K22 checkedIntegerWord in range", "{ let c: comptime<word> = " ++
      "checkedIntegerWord(200, 0, 255); return c; }"),
    ("K23 checkedIntegerWord out of range", "{ let c: comptime<word> = " ++
      "checkedIntegerWord(300, 0, 255); return c; }"),
    ("K24 the same at a word local", "{ let c: word = checkedIntegerWord(300, 0, 255); return c; }")] do
    expectRefused label std [] body "check"
  for (label, argument) in [("K43 mixi in range", "200"), ("K44 mixi out of range", "300")] do
    expectRefused label std
      [("function mixi(comptime n: integer, x: word) returns (word) { let c: comptime<word> = " ++
        "checkedIntegerWord(n, 0, 255); return c + x; }")]
      s!"mixi({argument}, a0)" "check"

/-- Where Lean and upstream differ. -/
private def testDifferences : IO Unit := do
  -- Upstream: `SC0411`, its evaluator does not run the loop.
  expectResults "K09 a for loop in the callee" std
    [("function sumTo(n: word) returns (word) { let s: word = 0; " ++
      "for (let i: word = 0; i < n; i = i + 1) { s = s + i; } return s; }")]
    "{ let c: comptime<word> = sumTo(4); return c; }" [6, 6]
  -- Upstream: `SC0411`, its closure lowering cannot hold the comptime capture.
  expectResults "K41 a lambda capturing a comptime local" "" []
    ("{ let k: comptime<word> = 5; let f: comptime<function (word) returns (word)> = " ++
      "lam (y: word) -> word { return primAddWord(k, y); }; return f(a0); }") [14, 4]
  -- Upstream: `SC0411`, the comptime parameter `n` is left in runtime code.
  expectResults "K42 a comptime and a runtime parameter" "" [r,
      ("function mix(comptime n: word, x: word) returns (word) { let c: comptime<word> = r(n); " ++
        "return primAddWord(c, x); }")]
    "mix(3, a0)" [12, 2]
  -- Upstream: `SC0410`, its depth of 128.
  expectResults "K07 the recursion 200 deep" std [down]
    "{ let c: comptime<word> = down(200); return c; }" [200, 200]
  -- Upstream accepts K40 with 10 and 0; the run reads the runtime local `x` the lambda captures.
  expectRefused "K40 a lambda capturing a runtime local" "" []
    ("{ let x: word = a0; let f: comptime<function (word) returns (word)> = " ++
      "lam (y: word) -> word { return primAddWord(x, y); }; return f(1); }")
    "staging: reads a runtime value"
  -- Upstream accepts K21 with 42. Lean's staging defers a builtin's call, so `integerAdd(x, 1)` at
  -- `integer` in `next` is refused (`stagedExpressionType`) whatever calls it, as `next(41)` alone is.
  expectRefused "K21 integerAdd in that helper" ""
    ["function next(comptime x: integer) returns (word) { return wordFromInteger(integerAdd(x, 1)); }"]
    "{ let c: comptime<word> = next(41); return c; }" "plan"
  -- Upstream accepts K17 with 3; Lean's call guard refuses a deferred argument.
  expectRefused "K17 s(r(3))" "" [r, static] "s(r(3))" "plan"
  -- Upstream accepts M05 with 16 and 6; the run does not hold a match binder.
  expectRefused "M05 an ordinary call of a match binder over a literal's part" "" [r]
    "{ match (7, a0) { case (a, b) { let c: comptime<word> = r(a); return primAddWord(c, b); } } }"
    "staging: not run, an unheld binder"

def run : IO Unit := do
  testAccepted
  testRefused
  testUnchanged
  testDifferences
  IO.println "staged calls: proposal 5's cases at upstream's results, refusals and differences GREEN"

end Tests.StagedCalls
