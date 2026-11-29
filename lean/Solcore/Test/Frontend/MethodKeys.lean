import Solcore.Frontend.SourceCompiler

/-!
# The methods of one implementation

Each method of an implementation is a specialization of its own: its key names the method by its
index in its implementation (`SpecializationKey.method`, set by `functionSignatureOfMethod`), so a
program may reach several methods of one implementation, called by name, through a function or
under an operator's method, as upstream runs them (M02 to M05); one method alone compiles as it did
(M01, M06). Each case is a program upstream's pinned checker was probed with
(`.upstream/std-mode/r8-two-methods-probe/`), at its results at 9 and 2^256 − 1.
-/

set_option autoImplicit false

namespace Tests.MethodKeys

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- `Box`'s two methods at one implementation, `W`'s. -/
private def box : String :=
  "trait Box<a, r> {\n    function wrap(x: r) returns (a);\n" ++
  "    function unwrap(x: a) returns (r);\n}\n" ++
  "enum W {\n    W(word)\n}\n" ++
  "impl Box<W, word> {\n    function wrap(x: word) returns (W) { return W(x); }\n" ++
  "    function unwrap(x: W) returns (word) { match (x) { case W(w) { return w; } } }\n}\n"

/-- Two methods of one type at one implementation, at `word`. -/
private def two : String :=
  "trait Two<t> {\n    function first(x: t) returns (word);\n" ++
  "    function second(x: t) returns (word);\n}\n" ++
  "impl Two<word> {\n    function first(x: word) returns (word) { return x; }\n" ++
  "    function second(x: word) returns (word) { return 7; }\n}\n"

/-- `+` at `W`, whose method calls both of `Box`'s methods. -/
private def addBoth : String :=
  "trait Add<t> {\n    function add(x: t, y: t) returns (t);\n}\n" ++
  "impl Add<W> {\n    function add(x: W, y: W) returns (W) { let l: word = Box.unwrap(x); " ++
  "let s: W = Box.wrap(l); return s; }\n}\n"

/-- `+` at `W`, whose method calls none. -/
private def addNone : String :=
  "trait Add<t> {\n    function add(x: t, y: t) returns (t);\n}\n" ++
  "impl Add<W> {\n    function add(x: W, y: W) returns (W) { return x; }\n}\n"

private def roundTrip : String :=
  "function roundTrip(x: word) returns (word) { let w: W = Box.wrap(x); " ++
  "let r: word = Box.unwrap(w); return r; }\n"

private def workspace (declarations : String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := "pragma solcore;\n" ++ declarations ++
        "function main(a0: word) returns (word) " ++ body ++ "\n" }]
  externalLibraries := []
}

private def options : SourceCompiler.Options :=
  {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024}

/-- The function `main` loaded, checked, compiled and run at 9 and 2^256 − 1, or the stage that
refused it. -/
private def runMain (raw : Workspace.RawWorkspace) : IO (Except String (List Nat)) := do
  let loaded ← match loadProgram raw with
    | .ok loaded => pure loaded
    | .error errors => return .error s!"load {reprStr errors}"
  let checked ← match checkLoadedProgram loaded 4096 with
    | .ok checked => pure checked
    | .error errors => return .error s!"check {reprStr errors}"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let compiled ← match SourceCompiler.compileChecked checked [seed] options with
    | .ok compiled => pure compiled
    | .error error => return .error s!"compile {reprStr error}"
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
        {inputValidationFuel := 4096, outputValidationFuel := 4096, executionFuel := 1000000} with
    | .ok (.succeeded completion) => match completion.value with
      | .word word => results := results ++ [word.val]
      | _ => return .error "value"
    | _ => return .error "run"
  return .ok results

private def expectResults (label : String) (raw : Workspace.RawWorkspace) (expected : List Nat) :
    IO Unit := do
  let found ← runMain raw
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {(reprStr found).take 600}"

def testOneMethod : IO Unit := do
  expectResults "M01 one method of an impl" (workspace box "{ let w: W = Box.wrap(a0); return 7; }")
    [7, 7]
  expectResults "M06 one method under an operator's method" (workspace (box ++ addNone)
    "{ let w: W = W(a0); let v: W = w + w; match (v) { case W(r) { return r; } } }") [9, maximum]

def testTwoMethods : IO Unit := do
  expectResults "M02 two methods of one impl, called by name" (workspace box
    "{ let w: W = Box.wrap(a0); let r: word = Box.unwrap(w); return r; }") [9, maximum]
  expectResults "M03 two methods through a function" (workspace (box ++ roundTrip)
    "{ return roundTrip(a0); }") [9, maximum]
  expectResults "M04 two methods of one type at one impl, at word" (workspace two
    "{ let a: word = Two.first(a0); let b: word = Two.second(a0); return b; }") [7, 7]
  expectResults "M05 two methods under an operator's method" (workspace (box ++ addBoth)
    "{ let w: W = Box.wrap(a0); let v: W = w + w; let r: word = Box.unwrap(v); return r; }")
    [9, maximum]

def run : IO Unit := do
  testOneMethod
  testTwoMethods
  IO.println
    "the methods of one implementation: each its own specialization, at upstream's results GREEN"

end Tests.MethodKeys
