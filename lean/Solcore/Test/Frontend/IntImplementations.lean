import Solcore.Frontend.SourceCompiler

/-!
# Implementations of the builtin `Int`

`Int` names the builtin trait where the module declares and imports no trait of that name, as
upstream's `Int` is seen by every module, and a program's own `Int` comes before it. An
implementation of the builtin has its one method `fromInteger(x: integer) returns (T)` at its
head's subject `T`, its parameter and its result each comptime or not, under `where` predicates
among the implementation's. One with a missing, extra or mismatched method is refused at its
signature (`testRefused`), where upstream accepts one whose method is wrong while no literal uses
it (S01 to S03, S05, S06). A `where` predicate of the builtin is solved at the builtin integer
types (`testBounds`), and an implementation's method is checked under the implementation's and
its own `where` predicates (`testImplementations`). Each case is a source upstream's pinned
checker was probed with (`.upstream/int-survey/unit2-corners/`, `unit2-s15/`, `unit2-b01/`), and
an accepted one runs at 9 and 2^256 − 1 with the results upstream's Hull gives.
-/

set_option autoImplicit false

namespace Tests.IntImplementations

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- A body that starts with `{` is `main`'s statements, any other the expression it returns. -/
private def workspace (imports declarations : List String) (body : String)
    (modules : List Workspace.RawSourceFile := []) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n" (["pragma solcore;"] ++ imports ++
        declarations ++ [s!"function main(a0: word) returns (word) " ++
          (if body.startsWith "{" then body else s!"\{ return {body}; }")]) }] ++ modules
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

private def expectResults (label : String) (raw : Workspace.RawWorkspace)
    (expected : List Nat) : IO Unit := do
  let found ← runMain raw [9, maximum]
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {reprStr found}"

/-- The checker refuses the workspace with one error that `expected` accepts. -/
private def expectRefused (label : String) (raw : Workspace.RawWorkspace)
    (expected : ProgramCheckError → Bool) : IO Unit :=
  match loadProgram raw with
  | .error errors => throw (IO.userError s!"{label}: not loaded: {reprStr errors}")
  | .ok loaded => match checkLoadedProgram loaded 4096 with
    | .ok _ => throw (IO.userError s!"{label}: accepted")
    | .error [error] =>
        assertTrue (expected error) s!"{label}: refused with {reprStr error}"
    | .error errors => throw (IO.userError s!"{label}: refused with {reprStr errors}")

/-- The parser refuses the workspace. -/
private def expectNotLoaded (label : String) (raw : Workspace.RawWorkspace) : IO Unit :=
  match loadProgram raw with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: loaded")

private def tag : List String := [
  "enum Tag { T(word) }",
  "function untag(t: Tag) returns (word) { match (t) { case Tag.T(w) { return w; } } }"]

private def fromInteger : String :=
  "function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: comptime<word> = wordFromInteger(x); return Tag.T(w); }"

private def implInt (methods : String) : String := s!"impl Int<Tag> \{ {methods} }"

private def same : String := "function same<a>(x: a) returns (a) where a: Int { return x; }"

private def lib : List Workspace.RawSourceFile := [
  { path := "lib.solc", content := String.intercalate "\n"
      (["pragma solcore;", "export { Tag(*), untag };"] ++ tag) }]

/-- Lean refuses an implementation of `Int` whose method is not the builtin's at its signature,
where upstream accepts it while no literal uses it (S01 to S03, S05, S06); the others both
refuse, upstream with the code in each label. -/
private def testRefused : IO Unit := do
  expectRefused "S01 no method" (workspace [] (tag ++ [implInt ""]) "untag(Tag.T(1))")
    fun | .signature (.missingImplMethod _ _ "fromInteger") => true | _ => false
  expectRefused "S02 an extra method"
    (workspace [] (tag ++ [implInt (fromInteger ++
      " function other() returns (word) { return 1; }")]) "untag(5)")
    fun | .signature (.extraImplMethod _ "other") => true | _ => false
  expectRefused "S03 two parameters"
    (workspace [] (tag ++ [implInt ("function fromInteger(comptime x: integer, y: word) " ++
      "returns (Tag) { return Tag.T(y); }")]) "untag(Tag.T(1))")
    fun | .signature (.implMethodSignatureMismatch _ _ _ _ _ _) => true | _ => false
  expectRefused "S04 a word parameter (SC0411)"
    (workspace [] (tag ++ [implInt
      "function fromInteger(x: word) returns (Tag) { return Tag.T(x); }"]) "untag(5)")
    fun | .signature (.implMethodSignatureMismatch _ _ _ _ _ _) => true | _ => false
  expectRefused "S05 a word result"
    (workspace [] (tag ++ [implInt
      "function fromInteger(comptime x: integer) returns (word) { return 1; }"])
      "untag(Tag.T(1))")
    fun | .signature (.implMethodSignatureMismatch _ _ _ _ _ _) => true | _ => false
  expectRefused "S06 another name"
    (workspace [] (tag ++ [implInt
      "function fromInt(comptime x: integer) returns (Tag) { return Tag.T(1); }"])
      "untag(Tag.T(1))")
    fun | .signature (.missingImplMethod _ _ "fromInteger") => true | _ => false
  expectRefused "S07 two implementations (SC0218)"
    (workspace [] (tag ++ [implInt fromInteger, implInt fromInteger]) "untag(5)")
    fun | .signature (.overlappingImplementation _ _) => true | _ => false
  expectRefused "S08 at a type parameter (SC0246)"
    (workspace [] (tag ++ ["impl<a> Int<a> { function fromInteger(comptime x: integer) " ++
      "returns (a) { return x; } }"]) "untag(Tag.T(1))")
    fun | .signature (.orphanImplementation _) => true | _ => false
  expectRefused "S09 an argument in the head (SC0217)"
    (workspace [] (tag ++ [s!"impl Int<Tag, word> \{ {fromInteger} }"]) "untag(Tag.T(1))")
    fun | .signatureFormation (.traitArityMismatch _ (.builtin .int) 1 2) => true | _ => false
  expectRefused "S10 an argument in a bound (SC0207)"
    (workspace [] ["function f<a>(x: a) returns (a) where a: Int<word> { return x; }"] "f(a0)")
    fun | .signatureFormation (.traitArityMismatch _ (.builtin .int) 1 2) => true | _ => false
  expectRefused "S11 beside neither the trait nor the type (SC0246)"
    (workspace ["import { Tag, untag } from lib;"] [implInt fromInteger] "untag(5)" lib)
    fun | .signature (.orphanImplementation _) => true | _ => false
  expectRefused "S13 a method predicate the implementation lacks (SC0406)"
    (workspace [] (tag ++ [implInt ("function fromInteger(comptime x: integer) returns (Tag) " ++
      "where Tag: Int { let w: comptime<word> = wordFromInteger(x); return Tag.T(w); }")])
      "untag(5)")
    fun | .signature (.implMethodUndeclaredPredicate _ _ _) => true | _ => false
  expectNotLoaded "S14 a result written `comptime Tag` (SC0001)"
    (workspace [] (tag ++ [implInt ("function fromInteger(comptime x: integer) returns " ++
      "(comptime Tag) { let w: comptime<word> = wordFromInteger(x); return Tag.T(w); }")])
      "untag(5)")
  expectRefused "I25 at word (SC0246)"
    (workspace [] ["impl Int<word> { function fromInteger(comptime x: integer) returns (word) " ++
      "{ return 3; } }"] "{ let w: word = 5; return w; }")
    fun | .signature (.orphanImplementation _) => true | _ => false

/-- A `where` predicate of the builtin `Int` holds at the builtin integer types and at no other
(W01, W03). -/
private def testBounds : IO Unit := do
  expectResults "W01 a bound at word" (workspace [] [same] "same(a0)") [9, maximum]
  expectRefused "W03 a bound at bool (SC0207)"
    (workspace [] [same] "{ let b: bool = same(true); return 1; }")
    fun | .noSolution _ _ => true | _ => false

/-- An implementation of the builtin `Int` is checked under the implementation's and its
method's `where` predicates (B01), and a program that has one and no literal at its type
compiles (W02, S15). -/
private def testImplementations : IO Unit := do
  expectResults "W02 an implementation beside a bound at its type"
    (workspace [] (tag ++ [implInt fromInteger, same]) "untag(same(Tag.T(3)))") [3, 3]
  expectResults "S15 a result typed comptime<Tag>"
    (workspace [] (tag ++ [implInt ("function fromInteger(comptime x: integer) returns " ++
      "(comptime<Tag>) { let w: comptime<word> = wordFromInteger(x); return Tag.T(w); }")])
      "untag(Tag.T(1))") [1, 1]
  expectRefused "B01 a method body of the wrong type (SC0201)"
    (workspace [] (tag ++ [implInt
      "function fromInteger(comptime x: integer) returns (Tag) { return true; }"])
      "untag(Tag.T(1))")
    fun | .methodInference _ _ => true | _ => false

def run : IO Unit := do
  testRefused
  testBounds
  testImplementations
  IO.println
    "implementations of the builtin Int: upstream's refusals, bounds and checked bodies GREEN"

end Tests.IntImplementations
