import Solcore.Frontend.SourceCompiler

/-!
# Operators that call their trait's method

An operator whose trait the module declares or imports is that trait's method called on its
operands, as upstream reads every operator. Lean keeps its own form, `.binary` or `.unary`, for
its profile, a trait of one parameter whose method is `(t, t) -> t`, or `-> bool` for `==` and
`>`, and for the builtins. Outside that profile the operator is the Source's method call
(`ExpressionForm.methodCall`): a method of two parameters, a method with several results or one of
another type, and a shift at a type no builtin shift takes, `Shl.bshl` and `Shr.bshr`
(`testAccepted`). Each case is a source upstream's pinned checker was probed with
(`.upstream/shift-survey/`), and an accepted one runs at 9 and 2^256 − 1 with the results
upstream's Hull gives. The builtin shifts and their rule at builtin types stay as they were
(`testUnchanged`).
-/

set_option autoImplicit false

namespace Tests.OperatorMethodCalls

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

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

private def tok : String := "enum Tok { Tok(word) }"

private def tokPair : String :=
  "match (x) { case Tok.Tok(a) { match (y) { case Tok.Tok(b) { return (a, b); } } } }"

/-- Lane D's operator shapes (`closure-by-value-ee3d8c/.upstream/lane-d-rows-8-13/opshape/`). -/
private def twoFive : String := "{ let s: Tok = Tok.Tok(5); let t: Tok = Tok.Tok(6); "

private def ut : String := "enum Ut { T(word) }"

private def untok : String :=
  "function untok(t: Ut) returns (word) { match (t) { case Ut.T(w) { return w; } } }"

private def amt : String := "enum Amt { A(word) }"

private def shl2 : String := "trait Shl<t, n> { function bshl(l: t, r: n) returns (t); }"

private def shr2 : String := "trait Shr<t, n> { function bshr(l: t, r: n) returns (t); }"

private def atWord : String :=
  "impl Shl<Ut, word> { function bshl(l: Ut, r: word) returns (Ut) { " ++
    "match (l) { case Ut.T(v) { return Ut.T(primAddWord(v, r)); } } } }"

private def amount : List String := [
  "trait Amount<n> { function amount(x: n) returns (word); }",
  "impl Amount<word> { function amount(x: word) returns (word) { return x; } }",
  "impl Amount<Amt> { function amount(x: Amt) returns (word) { match (x) { case Amt.A(w) { " ++
    "return w; } } } }"]

private def genericAmount : String :=
  "impl<n> Shl<Ut, n> where n: Amount { function bshl(l: Ut, r: n) returns (Ut) { " ++
    "match (l) { case Ut.T(v) { return Ut.T(primAddWord(v, amount(r))); } } } }"

private def twoAmounts : String :=
  "{ let w: word = 3; return primAddWord(untok(Ut.T(a0) << w), untok(Ut.T(0) << Amt.A(10))); }"

/-- The operators upstream accepts, with its results: Lean's method call outside its profile, and
its own form within it. -/
private def testAccepted : IO Unit := do
  expectResults "op01 two results, the implementation's written as one product"
    [tok, "trait Add<t> { function add(x: t, y: t) returns (word, word); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns ((word, word)) { " ++ tokPair ++ " } }"]
    (twoFive ++ "match (s + t) { case (u, v) { return v; } } }") [6, 6]
  expectResults "op02 two results"
    [tok, "trait Add<t> { function add(x: t, y: t) returns (word, word); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns (word, word) { " ++ tokPair ++ " } }"]
    (twoFive ++ "match (s + t) { case (u, v) { return v; } } }") [6, 6]
  expectResults "op03 one product result"
    [tok, "trait Add<t> { function add(x: t, y: t) returns ((word, word)); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns ((word, word)) { " ++ tokPair ++ " } }"]
    (twoFive ++ "match (s + t) { case (u, v) { return v; } } }") [6, 6]
  expectResults "op04 one result of another type"
    [tok, "trait Add<t> { function add(x: t, y: t) returns (word); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns (word) { " ++
        "match (x) { case Tok.Tok(a) { match (y) { case Tok.Tok(b) { return b; } } } } } }"]
    (twoFive ++ "return s + t; }") [6, 6]
  expectResults "op05 a word operand of a one-parameter trait"
    [tok, "trait Add<t> { function add(x: t, y: word) returns (word); }",
      "impl Add<Tok> { function add(x: Tok, y: word) returns (word) { " ++
        "match (x) { case Tok.Tok(a) { return y; } } } }"]
    "{ let s: Tok = Tok.Tok(5); return s + 7; }" [7, 7]
  expectResults "op06 a two-parameter trait"
    [tok, "trait Add<t, u> { function add(x: t, y: u) returns (word); }",
      "impl Add<Tok, word> { function add(x: Tok, y: word) returns (word) { " ++
        "match (x) { case Tok.Tok(a) { return y; } } } }"]
    "{ let s: Tok = Tok.Tok(5); return s + 7; }" [7, 7]
  expectResults "op08 ~ with two results"
    [tok, "trait BitNot<t> { function bnot(x: t) returns (word, word); }",
      "impl BitNot<Tok> { function bnot(x: Tok) returns (word, word) { " ++
        "match (x) { case Tok.Tok(a) { return (a, 9); } } } }"]
    "{ let s: Tok = Tok.Tok(5); match (~s) { case (u, v) { return v; } } }" [9, 9]
  expectResults "op09 at a product, the implementation's result written as one product"
    ["trait Add<t> { function add(x: t, y: t) returns (word, word); }",
      "impl Add<(word, word)> { function add(x: (word, word), y: (word, word)) " ++
        "returns ((word, word)) { return y; } }"]
    "{ let p: (word, word) = (1, 2); let q: (word, word) = (3, 4); match (p + q) { case (u, v) { return v; } } }"
    [4, 4]
  expectResults "op10 at a product"
    ["trait Add<t> { function add(x: t, y: t) returns (word, word); }",
      "impl Add<(word, word)> { function add(x: (word, word), y: (word, word)) " ++
        "returns (word, word) { return y; } }"]
    "{ let p: (word, word) = (1, 2); let q: (word, word) = (3, 4); match (p + q) { case (u, v) { return v; } } }"
    [4, 4]
  expectResults "op11 the results bound by a let"
    [tok, "trait Add<t> { function add(x: t, y: t) returns (word, word); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns (word, word) { " ++ tokPair ++ " } }"]
    (twoFive ++ "let r: (word, word) = s + t; match (r) { case (u, v) { return u; } } }") [5, 5]
  expectResults "op12 Lean's profile, its own form"
    [tok, "trait Add<t> { function add(x: t, y: t) returns (t); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok) returns (Tok) { return y; } }"]
    (twoFive ++ "match (s + t) { case Tok.Tok(v) { return v; } } }") [6, 6]
  -- Shifts at a declared type (`.upstream/shift-survey/`).
  expectResults "S01 Shl<Ut, word>, a declared value and a word amount" [ut, untok, shl2, atWord]
    "untok(Ut.T(a0) << 3)" [12, 2]
  expectResults "S02 Shl<Ut, Amt>, a declared amount"
    [ut, untok, amt, shl2,
      "impl Shl<Ut, Amt> { function bshl(l: Ut, r: Amt) returns (Ut) { match (l) { case Ut.T(v) { " ++
        "match (r) { case Amt.A(k) { return Ut.T(primAddWord(v, k)); } } } } } }"]
    "untok(Ut.T(a0) << Amt.A(2))" [11, 1]
  expectResults "S04 Shr<Ut, word>"
    [ut, untok, shr2,
      "impl Shr<Ut, word> { function bshr(l: Ut, r: word) returns (Ut) { match (l) { case Ut.T(v) { " ++
        "return Ut.T(primAddWord(v, primAddWord(r, r))); } } } }"]
    "untok(Ut.T(a0) >> 3)" [15, 5]
  expectResults "S05 a one-parameter Shl<t>, (t, t) -> t"
    [ut, untok, "trait Shl<t> { function bshl(l: t, r: t) returns (t); }",
      "impl Shl<Ut> { function bshl(l: Ut, r: Ut) returns (Ut) { return r; } }"]
    "untok(Ut.T(a0) << Ut.T(4))" [4, 4]
  expectResults "S06 a one-parameter Shl<t> with a word amount"
    [ut, untok, "trait Shl<t> { function bshl(l: t, r: word) returns (t); }",
      "impl Shl<Ut> { function bshl(l: Ut, r: word) returns (Ut) { return Ut.T(r); } }"]
    "untok(Ut.T(a0) << 6)" [6, 6]
  expectResults "S12 a two-parameter Add<Ut, word>"
    [ut, untok, "trait Add<t, u> { function add(x: t, y: u) returns (Ut); }",
      "impl Add<Ut, word> { function add(x: Ut, y: word) returns (Ut) { return Ut.T(y); } }"]
    "untok(Ut.T(a0) + 7)" [7, 7]
  expectResults "S15 a generic amount under no-coverage-condition"
    (["pragma no-coverage-condition Shl;", ut, untok, amt, shl2] ++ amount ++ [genericAmount])
    twoAmounts [22, 12]
  expectResults "S17 a generic shift under where t: Shl<n>"
    [ut, untok, shl2, atWord,
      "function shift<t, n>(x: t, k: n) returns (t) where t: Shl<n> { return x << k; }"]
    "{ let k: word = 4; return untok(shift(Ut.T(a0), k)); }" [13, 3]

/-- The forms upstream refuses. -/
private def testRefused : IO Unit := do
  expectRefused "op07 a method of three parameters, called with two"
    [tok, "trait Add<t> { function add(x: t, y: t, z: t) returns (word); }",
      "impl Add<Tok> { function add(x: Tok, y: Tok, z: Tok) returns (word) { return 1; } }"]
    "{ let s: Tok = Tok.Tok(5); return s + s; }" "check"
  expectRefused "S03 a generic amount without no-coverage-condition"
    ([ut, untok, amt, shl2] ++ amount ++ [genericAmount]) twoAmounts "check"
  expectRefused "S13 no Shl at the amount's type" [ut, untok, amt, shl2, atWord]
    "untok(Ut.T(a0) << Amt.A(2))" "check"

/-- Lean's builtin shifts and its rule at builtin types, as before. -/
private def testUnchanged : IO Unit := do
  -- Upstream refuses a shift at `word` with no `Shl` declared (`SC0207`); Lean's is builtin.
  expectResults "S07 a shift at word, no Shl declared" [] "a0 << 1" [18, 2 ^ 256 - 2]
  -- A program's `Shl` at a builtin type stays refused where it is declared.
  expectRefused "S08 a program's Shl<word, word>"
    [shl2, "impl Shl<word, word> { function bshl(l: word, r: word) returns (word) { return 5; } }"]
    "a0 << 1" "check"
  -- A compound `<<=` at a declared type waits for its own unit, where upstream gives 12 and 2.
  expectRefused "S14 a compound <<= at a declared type" [ut, untok, shl2, atWord]
    "{ let t: Ut = Ut.T(a0); t <<= 3; return untok(t); }" "check"

def run : IO Unit := do
  testAccepted
  testRefused
  testUnchanged
  IO.println "operator method calls: upstream's forms, refusals and results, and Lean's builtins GREEN"

end Tests.OperatorMethodCalls
