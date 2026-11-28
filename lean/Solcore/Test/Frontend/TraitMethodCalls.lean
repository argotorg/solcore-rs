import Solcore.Frontend.SourceCompiler

/-!
# Trait methods called by their names

A trait's method called by its name, bare (`size(x)`) or qualified by its trait (`Size.size(x)`),
is the Source's method call (`ExpressionForm.methodCall`), which both compilers lower. A bare call
reaches the one method of its name among the traits its module declares, after the module's locals,
functions and builtins and before a constructor that shares its type's name, as upstream's
`lookup_unqualified_class_method` finds it; a qualified one reaches the method of the trait the
module declares or imports under that name (`testAccepted`). Its arguments are inferred against
the method's parameter types, as a function's are (`testHints`). Both come before the compiler forms
Lean gives std's `Typedef`, `Length`, `CanStore`, `toArray` and `lidx`, which stand where the name
is std's, as upstream reads a program's own trait of such a name as its own
(`.upstream/unit2-draft/probes/`). The forms around them keep their
answers (`testUnchanged`), and the ones upstream refuses are refused (`testRefused`). Each case is
a source upstream's pinned checker was probed with (`.upstream/trait-call-survey/`), and an accepted
one runs at 9 and 2^256 − 1 with the results upstream's checked Hull gives. The differences that
stay are in `testDifferences`: a receiver's method, `a0.size()`, waits for its own unit, and a
method call at a comptime parameter is deferred where upstream evaluates it while staged. A method
call bound to a comptime local is run while compiling, so it is accepted with upstream's result.
-/

set_option autoImplicit false

namespace Tests.TraitMethodCalls

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

private def same : List Nat := [9, maximum]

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

private def expectResults (label : String) (imports declarations : List String) (body : String)
    (expected : List Nat) (modules : List Workspace.RawSourceFile := []) : IO Unit := do
  let found ← runMain (workspace imports declarations body modules) [9, maximum]
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {reprStr found}"

private def expectRefused (label : String) (imports declarations : List String) (body : String)
    (stage : String) (modules : List Workspace.RawSourceFile := []) : IO Unit := do
  let found ← runMain (workspace imports declarations body modules) [9]
  assertTrue (match found with | .error refused => refused == stage | .ok _ => false)
    s!"{label}: expected a refusal at {stage}, got {reprStr found}"

private def size : String := "trait Size<a> { function size(x: a) returns (word); }"

private def atWord : String :=
  "impl Size<word> { function size(x: word) returns (word) { return x; } }"

private def atBool : String :=
  "impl Size<bool> { function size(x: bool) returns (word) { return 1; } }"

private def len : List String := [
  "trait Len<a> { function size(x: a) returns (word); }",
  "impl Len<word> { function size(x: word) returns (word) { return 3; } }"]

private def tlib : List Workspace.RawSourceFile := [
  { path := "tlib.solc", content := String.intercalate "\n"
      ["pragma solcore;", "export { Size };", size, atWord] }]

private def static : String := "function s(comptime v: word) returns (comptime<word>) { return v; }"

/-- A program's own traits named like std's, whose methods return constants. -/
private def ownTypedef : String :=
  "trait Typedef<a> { function abs(x: word) returns (a); function rep(x: a) returns (word); } " ++
    "impl Typedef<word> { function abs(x: word) returns (word) { return 5; } " ++
    "function rep(x: word) returns (word) { return 7; } }"

private def ownLength : String :=
  "trait Length<a> { function length(x: a) returns (word); } " ++
    "impl Length<word> { function length(x: word) returns (word) { return 6; } }"

private def ownCanStore : String :=
  "trait CanStore<a> { function load(x: a) returns (word); " ++
    "function store(x: a, y: word) returns (word); } " ++
    "impl CanStore<word> { function load(x: word) returns (word) { return 8; } " ++
    "function store(x: word, y: word) returns (word) { return 9; } }"

private def ownToArray : List String :=
  ["trait Ta<a> { function toArray(x: a) returns (word); }",
    "impl Ta<word> { function toArray(x: word) returns (word) { return 4; } }"]

private def ownLidx : List String :=
  ["trait Lx<a> { function lidx(x: a, i: word) returns (word); }",
    "impl Lx<word> { function lidx(x: word, i: word) returns (word) { return 3; } }"]

private def ownRequire : List String :=
  ["trait Rq<a> { function require(x: a) returns (word); }",
    "impl Rq<word> { function require(x: word) returns (word) { return 2; } }"]

private def tdef : List Workspace.RawSourceFile := [
  { path := "tdef.solc", content := String.intercalate "\n"
      ["pragma solcore;", "export { Typedef };", ownTypedef] }]

/-- The calls upstream accepts, with its results. -/
private def testAccepted : IO Unit := do
  expectResults "T01 bare, at word" [] [size, atWord] "size(a0)" same
  expectResults "T02 qualified, at word" [] [size, atWord] "Size.size(a0)" same
  expectResults "T04 bare, at a program's own enum" []
    ["enum P { L(word), R }", size,
      "impl Size<P> { function size(x: P) returns (word) { match (x) { case P.L(w) { return w; } " ++
        "case P.R { return 0; } } } }"] "size(P.L(a0))" same
  expectResults "T06 a function of the method's name, qualified" []
    [size, atWord, "function size(x: word) returns (word) { return 7; }"] "Size.size(a0)" same
  expectResults "T08 a builtin's name, qualified" []
    ["trait T<a> { function inl(x: a) returns (word); }",
      "impl T<word> { function inl(x: word) returns (word) { return 5; } }"] "T.inl(a0)" [5, 5]
  expectResults "T09 the method before a same-name constructor" []
    ["enum sz { sz(word) }", "trait T<a> { function sz(x: a) returns (word); }",
      "impl T<word> { function sz(x: word) returns (word) { return 5; } }"] "sz(a0)" [5, 5]
  expectResults "T11 two traits with the method's name, qualified" [] ([size, atWord] ++ len)
    "Len.size(a0)" [3, 3]
  expectResults "T13 two parameters" []
    ["trait Both<a> { function both(x: a, y: a) returns (word); }",
      "impl Both<word> { function both(x: word, y: word) returns (word) { return y; } }"]
    "both(3, a0)" same
  expectResults "T14 the instance chosen by the expected result" []
    ["trait Make<a> { function make(x: word) returns (a); }",
      "impl Make<word> { function make(x: word) returns (word) { return x; } }",
      "impl Make<bool> { function make(x: word) returns (bool) { return true; } }"]
    "{ let m: word = make(a0); return m; }" same
  expectResults "T15 in a generic function, by its where clause" []
    [size, atWord, "function g<a>(x: a) returns (word) where a: Size { return size(x); }"]
    "g(a0)" same
  expectResults "T16 in an impl method, at a payload's type" []
    ["enum Box<a> { B(a) }", size, atWord,
      "impl<a> Size<Box<a>> where a: Size { function size(x: Box<a>) returns (word) { " ++
        "match (x) { case Box.B(p) { return size(p); } } } }"] "size(Box.B(a0))" same
  expectResults "T21 an imported trait, qualified" ["import { Size } from tlib;"] []
    "Size.size(a0)" same tlib
  expectResults "T24 a qualified method at a nested call" [] [size, atWord]
    "Size.size(Size.size(a0))" same
  expectResults "T26 two impls, chosen by the argument" [] [size, atWord, atBool]
    "{ let b: word = size(true); return size(a0); }" same
  expectResults "T27 a two-parameter trait" []
    ["trait Conv<a, b> { function conv(x: a) returns (b); }",
      "impl Conv<word, word> { function conv(x: word) returns (word) { return x; } }"]
    "{ let w: word = conv(a0); return w; }" same
  expectResults "T29 a default impl, bare" []
    [size, "default impl<a> Size<a> { function size(x: a) returns (word) { return 32; } }"]
    "size(true)" [32, 32]
  expectResults "U04 a comptime value as a method call's argument" [] [size, atWord, static]
    "size(s(3))" [3, 3]
  -- A program's own trait named like std's is its own, before Lean's compiler forms.
  expectResults "O01 an own Typedef, qualified rep" [] [ownTypedef] "Typedef.rep(a0)" [7, 7]
  expectResults "O02 an own Typedef, qualified abs" [] [ownTypedef]
    "{ let w: word = Typedef.abs(a0); return w; }" [5, 5]
  expectResults "O03 an own Typedef, bare rep" [] [ownTypedef] "rep(a0)" [7, 7]
  expectResults "O04 an own Typedef, bare abs" [] [ownTypedef]
    "{ let w: word = abs(a0); return w; }" [5, 5]
  expectResults "O05 an own Length, qualified" [] [ownLength] "Length.length(a0)" [6, 6]
  expectResults "O06 an own Length, bare" [] [ownLength] "length(a0)" [6, 6]
  expectResults "O07 an own CanStore, qualified load" [] [ownCanStore] "CanStore.load(a0)" [8, 8]
  expectResults "O08 an own CanStore, qualified store" [] [ownCanStore] "CanStore.store(a0, 4)"
    [9, 9]
  expectResults "O09 an own CanStore, bare load" [] [ownCanStore] "load(a0)" [8, 8]
  expectResults "O10 an own CanStore, bare store" [] [ownCanStore] "store(a0, 4)" [9, 9]
  expectResults "O11 an imported own Typedef, qualified" ["import { Typedef } from tdef;"] []
    "Typedef.rep(a0)" [7, 7] tdef
  expectResults "O13 an own Typedef beside import std" ["import std;"] [ownTypedef]
    "Typedef.rep(a0)" [7, 7]
  expectResults "L01 an own method named lidx, bare" [] ownLidx "lidx(a0, 1)" [3, 3]
  expectResults "L02 an own method named toArray, bare" [] ownToArray "toArray(a0)" [4, 4]
  -- A plain import of std binds no bare name, so the method stays the module's own.
  expectResults "B05 import std beside an own method toArray" ["import std;"] ownToArray
    "toArray(a0)" [4, 4]
  expectResults "B09 an own method named like std's require, no import" [] ownRequire
    "require(a0)" [2, 2]
  -- Upstream evaluates the call while staged; Lean's compiler runs it.
  expectResults "U03 a method call bound to a comptime local" [] [size, atWord]
    "{ let k: comptime<word> = 3; let c: comptime<word> = size(k); return c; }" [3, 3]

/-- The forms around a method call, as Lean read them before. -/
private def testUnchanged : IO Unit := do
  expectResults "T05 a function of the method's name, bare" []
    [size, atWord, "function size(x: word) returns (word) { return 7; }"] "size(a0)" [7, 7]
  expectResults "T12 a local of the method's name" [] [size, atWord]
    "{ let size = lam (x: word) { return 4; }; return size(a0); }" [4, 4]
  -- std's `Typedef`, imported by its name, keeps Lean's compiler forms.
  expectResults "C03 std's Typedef at a synonym" ["import { Typedef } from std;"] ["type T = word;"]
    "{ let t: T = Typedef.abs(a0); return Typedef.rep(t); }" same

/-- The forms upstream refuses. -/
private def testRefused : IO Unit := do
  -- The builtin `inl` comes before the method, as upstream's builtin terms do (`SC0201`).
  expectRefused "T07 a builtin's name, bare" []
    ["trait T<a> { function inl(x: a) returns (word); }",
      "impl T<word> { function inl(x: word) returns (word) { return 5; } }"] "inl(a0)" "check"
  expectRefused "T10 two traits with the method's name, bare" [] ([size, atWord] ++ len)
    "size(a0)" "check"
  expectRefused "T17 no instance at the argument's type" [] [size, atWord] "size(true)" "check"
  expectRefused "T19 the method as a value" []
    [size, atWord,
      "function app(g: function (word) returns (word), x: word) returns (word) { return g(x); }"]
    "app(size, a0)" "check"
  expectRefused "T20 an imported trait, bare" ["import { Size } from tlib;"] [] "size(a0)" "check"
    tlib
  expectRefused "T22 a module's trait, module-qualified" ["import tlib;"] []
    "tlib.Size.size(a0)" "check" tlib
  expectRefused "T23 a wildcard import's trait, bare" ["import * from tlib;"] [] "size(a0)" "check"
    tlib
  expectRefused "T25 an unknown method of a trait" [] [size, atWord] "Size.length(a0)" "check"
  expectRefused "O12 an imported own Typedef, bare" ["import { Typedef } from tdef;"] [] "rep(a0)"
    "check" tdef
  -- A function of std the module imports by the name, selected or by a wildcard, comes before
  -- the module's own method, so upstream calls std's function, at the wrong arguments here.
  expectRefused "B01 std's toArray imported by name beside an own method"
    ["import { toArray } from std;"] ownToArray "toArray(a0)" "check"
  expectRefused "B02 std's lidx imported by name beside an own method" ["import { lidx } from std;"]
    ownLidx "lidx(a0, 1)" "check"
  expectRefused "B03 std's toArray by a wildcard beside an own method" ["import * from std;"]
    ownToArray "toArray(a0)" "check"
  expectRefused "B04 std's lidx by a wildcard beside an own method" ["import * from std;"] ownLidx
    "lidx(a0, 1)" "check"
  expectRefused "B06 std's require imported by name beside an own method"
    ["import { require } from std;"] ownRequire "require(a0)" "check"
  expectRefused "B07 std's require by a wildcard beside an own method" ["import * from std;"]
    ownRequire "require(a0)" "check"

/-- A data type and its reader, for a leading-dot argument. -/
private def option : List String := [
  "enum Option { None, Some(word) }",
  "function unwrap(o: Option) returns (word) { match (o) { case Option.None { return 0; } " ++
    "case Option.Some(v) { return v; } } }"]

private def optionMethod : List String := [
  "trait C<a> { function m(x: a, o: Option) returns (word); }",
  "impl C<word> { function m(x: word, o: Option) returns (word) { return unwrap(o); } }"]

private def lambdaMethod : List String := [
  "trait K<a> { function k(x: a, f: function (word) returns (Option)) returns (word); }",
  "impl K<word> { function k(x: word, f: function (word) returns (Option)) returns (word) " ++
    "{ return unwrap(f(x)); } }"]

private def boolMethod : List String := [
  "trait P<a> { function p(x: a, b: bool) returns (word); }",
  "impl P<word> { function p(x: word, b: bool) returns (word) { if (b) { return 7; } return 0; } }"]

private def ownParameterMethod : List String := [
  "trait D<a> { function d(x: a) returns (word); }",
  "impl D<Option> { function d(x: Option) returns (word) { return unwrap(x); } }"]

private def optionFirstMethod : List String := [
  "trait E<a> { function e(o: Option, x: a) returns (word); }",
  "impl E<word> { function e(o: Option, x: word) returns (word) { return unwrap(o); } }"]

private def generic : List String := [
  "enum Opt<t> { None, Some(t) }",
  "function get(o: Opt<word>) returns (word) { match (o) { case Opt.None { return 0; } " ++
    "case Opt.Some(v) { return v; } } }"]

private def genericAfter : List String := [
  "trait G<a> { function g(x: a, o: Opt<a>) returns (word); }",
  "impl G<word> { function g(x: word, o: Opt<word>) returns (word) { return get(o); } }"]

private def genericBefore : List String := [
  "trait H<a> { function h(o: Opt<a>, x: a) returns (word); }",
  "impl H<word> { function h(o: Opt<word>, x: word) returns (word) { return get(o); } }"]

private def tr : List Workspace.RawSourceFile := [
  { path := "tr.solc", content := String.intercalate "\n"
      (["pragma solcore;", "export { C, Option(*), unwrap };"] ++ option ++ optionMethod) }]

/-- A trait method's arguments are inferred against the method's parameter types at its trait's
fresh types, as upstream infers the method first and takes its parameters
(`.upstream/unit2-draft/probes/hinted-trait-calls/`): a leading-dot constructor, a leading-dot
`bool` and a lambda with a leading-dot result, bare and qualified, declared or imported; a
leading dot at the trait's own parameter has no type to resolve against, as upstream refuses it. -/
private def testHints : IO Unit := do
  expectResults "A01 bare, a leading-dot argument" [] (option ++ optionMethod) "m(a0, .Some(6))"
    [6, 6]
  expectResults "A02 qualified, a leading-dot argument" [] (option ++ optionMethod)
    "C.m(a0, .Some(6))" [6, 6]
  expectResults "A03 bare, a lambda with a leading-dot result" [] (option ++ lambdaMethod)
    "k(a0, lam (y) { return .Some(y); })" same
  expectResults "A04 qualified, a lambda with a leading-dot result" [] (option ++ lambdaMethod)
    "K.k(a0, lam (y) { return .Some(y); })" same
  expectResults "A05 bare, a leading-dot bool" [] boolMethod "p(a0, .true)" [7, 7]
  expectResults "A07 the leading-dot argument before the trait's parameter" []
    (option ++ optionFirstMethod) "e(.Some(6), a0)" [6, 6]
  expectResults "A08 an imported trait, qualified" ["import { C, Option, unwrap } from tr;"] []
    "C.m(a0, .Some(6))" [6, 6] tr
  expectResults "A10 a generic data type at the trait's parameter, after it" []
    (generic ++ genericAfter) "g(a0, .Some(5))" [5, 5]
  expectResults "A11 a generic data type at the trait's parameter, before it" []
    (generic ++ genericBefore) "h(.Some(5), a0)" [5, 5]
  expectResults "A12 the constructor named" [] (option ++ optionMethod)
    "m(a0, Option.Some(6))" [6, 6]
  expectRefused "A06 a leading dot at the trait's own parameter" [] (option ++ ownParameterMethod)
    "d(.Some(6))" "check"
  expectRefused "A09 an imported trait, bare" ["import { C, Option, unwrap } from tr;"] []
    "m(a0, .Some(6))" "check" tr

/-- The differences from upstream that stay. -/
private def testDifferences : IO Unit := do
  -- Upstream calls a receiver's trait method, with the receiver its first argument; that is its
  -- own unit.
  expectRefused "T18 a receiver's method" [] [size, atWord] "a0.size()" "check"
  -- A method call is deferred, as an ordinary call is, where upstream evaluates it while staged
  -- and accepts these with 3; the call guard refuses a deferred argument.
  expectRefused "U01 a method call at a comptime parameter" [] [size, atWord, static]
    "{ let k: comptime<word> = 3; return s(size(k)); }" "compile"
  expectRefused "U02 qualified, at a comptime parameter" [] [size, atWord, static]
    "{ let k: comptime<word> = 3; return s(Size.size(k)); }" "compile"

def run : IO Unit := do
  testAccepted
  testUnchanged
  testRefused
  testHints
  testDifferences
  IO.println "trait method calls: upstream's forms, refusals, results and argument hints, and the differences GREEN"

end Tests.TraitMethodCalls
