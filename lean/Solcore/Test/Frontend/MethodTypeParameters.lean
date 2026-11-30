import Solcore.Frontend.SourceCompiler

/-!
# A trait method's own type parameters

A trait method may declare type parameters of its own after its trait's, and an implementation
method declares as many, which stand for them by position
(`ProgramTraitMethodSignature.typeParameters`, `ProgramImplMethodSignature.typeParameters`). Each
case is a probe that upstream's checker was run with (`.upstream/lane-d-rows-8-13/methodgen/`).
Declarations that upstream accepts are accepted, compiled and run, and a method's body resolves its
own names (`testAccepted`). Refused declarations are refused by the error that names their
difference (`testRefused`). A call of such a method is checked: the checker instantiates its own
type parameters at fresh types and records their type arguments, and the compiler refuses the
call until its selection takes them (`testCalls`). The differences from upstream are in
`testDifferences`.
-/

set_option autoImplicit false

namespace Tests.MethodTypeParameters

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

/-- A program of the declarations and a `main` whose statements are `body`. -/
private def workspace (declarations : List String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++
        declarations ++ [s!"function main(a0: word) returns (word) \{ {body} }"]) }]
  externalLibraries := []
}

/-- The program checked, or the errors that refused it. -/
private def check (declarations : List String) (body : String) :
    IO (Except (List ProgramCheckError) CheckedProgram) := do
  match loadProgram (workspace declarations body) with
  | .ok loaded => pure (checkLoadedProgram loaded 4096)
  | .error _ => throw (IO.userError "load")

/-- The function `main` checked, compiled and run at each input, or the stage that refused it. -/
private def runMain (declarations : List String) (body : String) (inputs : List Nat) :
    IO (Except String (List Nat)) := do
  let loaded ← match loadProgram (workspace declarations body) with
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

/-- The declarations accepted, and `main`, returning its input, run at 9. -/
private def expectAccepted (label : String) (declarations : List String) : IO Unit := do
  let found ← runMain declarations "return a0;" [9]
  assertTrue (match found with | .ok results => results == [9] | .error _ => false)
    s!"{label}: expected [9], got {reprStr found}"

/-- The program refused while checking, by an error that `refuses` accepts. -/
private def expectRefused (label : String) (declarations : List String) (body : String)
    (refuses : ProgramCheckError → Bool) : IO Unit := do
  match ← check declarations body with
  | .error errors => assertTrue (errors.any refuses) s!"{label}: refused by {reprStr errors}"
  | .ok _ => throw (IO.userError s!"{label}: accepted")

private def countMismatch (expected actual : Nat) : ProgramCheckError → Bool
  | .signature (.implMethodTypeParameterMismatch _ _ found given) =>
      found == expected && given == actual
  | _ => false

private def signatureMismatch : ProgramCheckError → Bool
  | .signature (.implMethodSignatureMismatch ..) => true
  | _ => false

private def undeclaredPredicate : ProgramCheckError → Bool
  | .signature (.implMethodUndeclaredPredicate ..) => true
  | _ => false

private def duplicateName (name : String) : ProgramCheckError → Bool
  | .signature (.typeResolution _ (.duplicateGenericParameter found _ _)) => found == name
  | _ => false

/-- The program checked, and then refused by the compiler. -/
private def expectCheckedNotCompiled (label : String) (declarations : List String)
    (body : String) : IO Unit := do
  let found ← runMain declarations body [9]
  assertTrue (match found with | .error stage => stage == "compile" | .ok _ => false)
    s!"{label}: expected the compiler's refusal, got {reprStr found}"

/-- A requirement that no implementation proves. -/
private def unprovable : ProgramCheckError → Bool
  | .noSolution _ _ => true
  | _ => false

private def mix : String := "trait Mix<a> { function mix<u>(x: a, y: u) returns (word); }"

private def mixAtWord : String :=
  "impl Mix<word> { function mix<u>(x: word, y: u) returns (word) { return x; } }"

private def size : List String := [
  "trait Size<a> { function size(x: a) returns (word); }",
  "impl Size<word> { function size(x: word) returns (word) { return x; } }",
  "impl Size<bool> { function size(x: bool) returns (word) { return 1; } }"]

private def sizedMix : String :=
  "trait Mix<a> { function mix<u>(x: a, y: u) returns (word) where u: Size; }"

private def sizedMixAtWord : String :=
  "impl Mix<word> { function mix<u>(x: word, y: u) returns (word) where u: Size { return size(y); } }"

private def choice : List String := [
  "enum Choice { Choice(word) }",
  "function un(c: Choice) returns (word) { match (c) { case Choice(w) { return w; } } }"]

private def empty : List String := [
  "enum Maybe<t> { Nothing, Just(t) }",
  "trait Empty<a> { function empty<u>(x: a) returns (Maybe<u>); }",
  "impl Empty<word> { function empty<u>(x: word) returns (Maybe<u>) { return Maybe.Nothing; } }"]

private def defaultMix : String :=
  "default impl<a> Mix<a> { function mix<u>(x: a, y: u) returns (word) { return 5; } }"

private def add : List String := [
  "trait Add<a> { function add<u>(l: a, r: a) returns (a); }",
  "impl Add<Choice> { function add<u>(l: Choice, r: Choice) returns (Choice) { return r; } }"]

private def box : String := "enum Box<t> { Box(t) }"

/-- The declarations upstream accepts. -/
private def testAccepted : IO Unit := do
  expectAccepted "g01 T28's method" [mix, mixAtWord]
  expectAccepted "g02a T30's, its body proving its own parameter's predicate"
    (size ++ [sizedMix, sizedMixAtWord])
  expectAccepted "g03c renamed" [mix,
    "impl Mix<word> { function mix<w>(x: word, y: w) returns (word) { return x; } }"]
  expectAccepted "g03e without its trait method's predicate" (size ++ [sizedMix, mixAtWord])
  expectAccepted "g04 a parameter only the result mentions" empty
  expectAccepted "g05 a default implementation's method" [mix, defaultMix]
  expectAccepted "g06 an operator's trait method" (choice ++ add)
  expectAccepted "a body's annotation at its own parameter" [mix,
    "impl Mix<word> { function mix<u>(x: word, y: u) returns (word) { let z: u = y; return x; } }"]
  expectAccepted "its own after its implementation's" [mix, box,
    "impl<t> Mix<Box<t>> { function mix<u>(x: Box<t>, y: u) returns (word) { let z: u = y; return 1; } }"]
  expectAccepted "two methods, each with its own" [
    "trait Two<a> { function f<u>(x: a, y: u) returns (word); function g<v, w>(x: a, y: v, z: w) returns (word); }",
    "impl Two<word> { function f<u>(x: word, y: u) returns (word) { return x; } " ++
      "function g<v, w>(x: word, y: v, z: w) returns (word) { let k: w = z; return x; } }"]

/-- The declarations refused, as upstream refuses them. -/
private def testRefused : IO Unit := do
  expectRefused "g03a concrete where its trait method has its own" [mix,
    "impl Mix<word> { function mix(x: word, y: bool) returns (word) { return x; } }"]
    "return a0;" (countMismatch 1 0)
  expectRefused "g03d reordered, compared by position" [
    "trait Pair<a> { function pair<u, v>(x: a, y: u, z: v) returns (word); }",
    "impl Pair<word> { function pair<v, u>(x: word, y: u, z: v) returns (word) { return x; } }"]
    "return a0;" signatureMismatch
  expectRefused "g03f a predicate its trait method does not declare" (size ++ [mix, sizedMixAtWord])
    "return a0;" undeclaredPredicate
  expectRefused "an implementation method's own named like its implementation's" [mix, box,
    "impl<t> Mix<Box<t>> { function mix<t>(x: Box<t>, y: t) returns (word) { return 1; } }"]
    "return a0;" (duplicateName "t")

/-- The calls of such a method: checked, at fresh types for its own parameters, and refused by the
compiler until its selection takes their type arguments. Its own parameter's predicate is proved
at the call, so an unprovable one is refused by the checker (`g02b`, upstream's `SC0207`). -/
private def testCalls : IO Unit := do
  expectCheckedNotCompiled "g01a bare" [mix, mixAtWord] "return mix(a0, true);"
  expectCheckedNotCompiled "g01b qualified" [mix, mixAtWord] "return Mix.mix(a0, true);"
  expectCheckedNotCompiled "g01c from a generic caller" [mix, mixAtWord,
    "function g<t>(x: t) returns (word) where t: Mix { return mix(x, true); }"] "return g(a0);"
  expectCheckedNotCompiled "a receiver's call" [mix, mixAtWord] "return a0.mix(true);"
  expectCheckedNotCompiled "two calls at two types" [mix, mixAtWord]
    "let x: word = mix(a0, true); return mix(x, a0);"
  expectCheckedNotCompiled "g02a with its own parameter's predicate"
    (size ++ [sizedMix, sizedMixAtWord]) "return mix(a0, true);"
  expectRefused "g02b its own parameter's predicate unprovable"
    (size ++ choice ++ [sizedMix, sizedMixAtWord]) "return mix(a0, Choice.Choice(1));" unprovable
  expectCheckedNotCompiled "g04 its own parameter determined by the result" empty
    "let m: Maybe<bool> = empty(a0); match (m) { case .Nothing { return 3; } case .Just(b) { return 4; } }"
  expectCheckedNotCompiled "g05 a default implementation's method" [mix, defaultMix]
    "return mix(a0, true);"
  expectCheckedNotCompiled "g06 an operator whose trait method has its own" (choice ++ add)
    "let c: Choice = Choice.Choice(9) + Choice.Choice(1); return un(c);"

/-- The differences from upstream that stay: upstream accepts each of these. -/
private def testDifferences : IO Unit := do
  -- Upstream accepts an implementation method with more own parameters than its trait method's;
  -- Lean takes as many, which stand for them by position.
  expectRefused "g03b one more than its trait method's" [mix,
    "impl Mix<word> { function mix<u, v>(x: word, y: u) returns (word) { return x; } }"]
    "return a0;" (countMismatch 1 2)
  -- The builtin `fromInteger` has no own parameters, so an implementation's has none either.
  expectRefused "g07 Int's fromInteger with its own" (choice ++
    ["impl Int<Choice> { function fromInteger<u>(comptime x: integer) returns (Choice) { return Choice.Choice(7); } }"])
    "return a0;" (countMismatch 0 1)
  -- Upstream lets a method's own parameter shadow its trait's, and repeat a name; Lean refuses
  -- both, as it refuses a declaration's repeated name.
  expectRefused "a trait method's own named like its trait's"
    ["trait Mix<a> { function mix<a>(x: a) returns (word); }"] "return a0;" (duplicateName "a")
  expectRefused "one name twice" ["trait Mix<a> { function mix<u, u>(x: a, y: u) returns (word); }"]
    "return a0;" (duplicateName "u")

def run : IO Unit := do
  testAccepted
  testRefused
  testCalls
  testDifferences
  IO.println "trait methods' own type parameters: declarations, refusals and the calls checked GREEN"

end Tests.MethodTypeParameters
