import Solcore.Frontend.SourceCompiler

/-!
# Literals at a program's type

A literal whose open target finalization closes at a program's type is the literal that type's
`fromInteger` makes (`ExpressionForm.fromIntegerLiteral`), as the Rust compiler calls
`Int.fromInteger` there. The checker accepts it where an implementation of the builtin `Int` proves
its requirement and refuses it where none does. The compiler lowers it as a call of that
`fromInteger` on its signed value, with the Rust compiler's results, and runs the call once while
compiling, so a `fromInteger` that fails on the literal refuses the program, as the Rust compiler
refuses it (`testChecked`). A method's literal is run as a function's, each at a root no source
names, so a run that reaches the literal's function or `main` runs that function. A literal at a
type parameter that a builtin integer type instantiates is that type's builtin literal, refused
while compiling out of the type's range. A trait-free operator that waited for such a literal is
refused with its trait's or function's name at the type (`validateDeferredOperator`), as the Rust
compiler finds no implementation of the trait there, and one whose trait the program declares is
that trait's method (`testDeferredOperators`). The cases were checked with the Rust compiler.

The cases in `testDifferences` compare Lean with the Rust compiler.
- D09, `x += 1` with `Add` at the type, is refused (`compoundTargetNotSupported`), where the Rust
  compiler accepts it with 1006: Lean takes a compound assignment as the builtin, always.
- D10, `~x` meeting `word` with no `BitNot`, is accepted with 2^256 − 6, where the Rust compiler
  refuses it (`SC0207`): Lean's builtin `~` at `word` needs no trait.
- Both compilers accept C09, `untag(true ? 3 : 4)`, and give 3.
- In R01, `fromInteger` calls the helper that contains the literal. Lean gives 5. In R02 it
  calls `main`, and Lean runs out of fuel during compilation. The Rust compiler refuses both
  (`SC0409`).
-/

set_option autoImplicit false

namespace Tests.LiteralTargets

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

private def options : SourceCompiler.Options :=
  {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024}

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
    | .error [error] => assertTrue (expected error) s!"{label}: refused with {reprStr error}"
    | .error errors => throw (IO.userError s!"{label}: refused with {reprStr errors}")

/-- The checker accepts the workspace, and the compiler refuses it with the compiler's error that
`expected` accepts. -/
private def expectCompileRefused (label : String) (raw : Workspace.RawWorkspace)
    (expected : SourceCoreCompiler.Error → Bool) : IO Unit :=
  match loadProgram raw with
  | .error errors => throw (IO.userError s!"{label}: not loaded: {reprStr errors}")
  | .ok loaded => match checkLoadedProgram loaded 4096 with
    | .error errors => throw (IO.userError s!"{label}: refused while checking: {reprStr errors}")
    | .ok checked =>
        let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
        match SourceCompiler.compileChecked checked [seed] options with
        | .ok _ => throw (IO.userError s!"{label}: compiled")
        | .error (.compilation error) => assertTrue (expected error)
            s!"{label}: refused while compiling with {(reprStr error).take 600}"
        | .error error =>
            throw (IO.userError s!"{label}: refused with {(reprStr error).take 600}")

/-- Lean runs out of fuel compiling the literal. The Rust compiler reports nontermination
(`SC0410`). -/
private def literalRunOutOfFuel : SourceCoreCompiler.Error → Bool
  | .fromIntegerLiteral _ _ (.outOfFuel _) => true
  | _ => false

/-- A literal whose run's program does not compile is refused while compiling. -/
private def literalSliceNotRun : SourceCoreCompiler.Error → Bool
  | .fromIntegerLiteral _ _ (.notRun (.slice _)) => true
  | _ => false

/-- The lowering refuses a literal with this value out of its fixed-width type's range, as it
refuses one written at the type. -/
private def literalOutOfRange (value : Int) : SourceCoreCompiler.Error → Bool
  | .compilation (.compatible (.functions (.lowering (.literalEvidence
      { reason := .integerLiteralOutOfRange _ found, .. })))) => found == value
  | _ => false

private def tag : List String := [
  "enum Tag { T(word) }",
  "function untag(t: Tag) returns (word) { match (t) { case Tag.T(w) { return w; } } }"]

private def fromC : String :=
  "impl Int<Tag> { function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: comptime<word> = wordFromInteger(x); return Tag.T(w); } }"

/-- A `fromInteger` that fails on its argument: its helper recurses without end above 9. -/
private def fromChecked : List String := [
  "function checked(comptime x: integer) returns (word) { " ++
    "if (integerLt(9, x)) { return checked(x); } return wordFromInteger(x); }",
  "impl Int<Tag> { function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: comptime<word> = checked(x); return Tag.T(w); } }"]

/-- A generic implementation of `Int` whose `fromInteger` returns `Box.B(value)`, a literal at
`a`. -/
private def box (value : String) : List String := [
  "enum Box<a> { B(a) }",
  "function first<a>(b: Box<a>) returns (a) { match (b) { case Box.B(x) { return x; } } }",
  "impl<a> Int<Box<a>> where a: Int { function fromInteger(comptime x: integer) returns (Box<a>) " ++
    "{ return Box.B(" ++ value ++ "); } }"]

/-- A generic function whose literal is at its type parameter, which `untag(lit())` makes `Tag`. -/
private def literalAt (value : String) : String :=
  "function lit<a>() returns (a) where a: Int { return " ++ value ++ "; }"

/-- `BitNot` at `Tag`, whose method returns a literal at `Tag`. -/
private def bitNotReturning (value : String) : List String := [
  "trait BitNot<a> { function bnot(x: a) returns (a); }",
  "impl BitNot<Tag> { function bnot(x: Tag) returns (Tag) { return " ++ value ++ "; } }"]

private def notMethodBody : String := "{ let t: Tag = Tag.T(1); let y = ~t; return untag(y); }"

/-- A second program type with `Int`, and `BitNot` at `Box<a>` under `where a: Int`, whose method
returns `Box.B(20)`, a literal at `a`: the method's literal at `Tag2` and at `Tag`. -/
private def tag2 : List String := [
  "enum Tag2 { U(word) }",
  "function untag2(t: Tag2) returns (word) { match (t) { case Tag2.U(w) { return w; } } }",
  "impl Int<Tag2> { function fromInteger(comptime x: integer) returns (Tag2) { " ++
    "let w: comptime<word> = wordFromInteger(x); return Tag2.U(w); } }"]
private def boxedNot : List String := [
  "enum Box<a> { B(a) }",
  "function first<a>(b: Box<a>) returns (a) { match (b) { case Box.B(x) { return x; } } }",
  "trait BitNot<a> { function bnot(x: a) returns (a); }",
  "impl<a> BitNot<Box<a>> where a: Int { function bnot(x: Box<a>) returns (Box<a>) " ++
    "{ return Box.B(20); } }"]
private def twoBody : String :=
  "{ let p: Box<Tag2> = Box.B(Tag2.U(1)); let q: Box<Tag> = Box.B(Tag.T(1)); " ++
    "let x = ~p; let y = ~q; return untag2(first(x)); }"

/-- A `fromInteger` that calls the function holding the literal, `helper`, whose literal is in the
branch its call from `fromInteger` does not take. -/
private def fromHelper : List String := [
  "function helper(comptime x: integer) returns (word) { " ++
    "if (integerLt(x, 1)) { let t: Tag = 5; return untag(t); } return wordFromInteger(x); }",
  "impl Int<Tag> { function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: word = helper(x); return Tag.T(w); } }"]

/-- A `fromInteger` that calls `main`, whose literal calls it again. -/
private def fromMain : String :=
  "impl Int<Tag> { function fromInteger(comptime x: integer) returns (Tag) { " ++
    "let w: comptime<word> = wordFromInteger(x); return Tag.T(main(w)); } }"

private def bitNot : List String := [
  "trait BitNot<a> { function bnot(x: a) returns (a); }",
  "impl BitNot<Tag> { function bnot(x: Tag) returns (Tag) { match (x) { case Tag.T(w) " ++
    "{ return Tag.T(primAddWord(w, 100)); } } } }"]

private def add : List String := [
  "trait Add<a> { function add(x: a, y: a) returns (a); }",
  "impl Add<Tag> { function add(x: Tag, y: Tag) returns (Tag) { match (x) { case Tag.T(p) { " ++
    "match (y) { case Tag.T(q) { return Tag.T(primAddWord(primAddWord(p, q), 1000)); } } } } } }"]

private def eq : List String := [
  "trait Eq<a> { function eq(x: a, y: a) returns (bool); }",
  "impl Eq<Tag> { function eq(x: Tag, y: Tag) returns (bool) { return true; } }"]

private def notBody : String := "{ let x = 5; let y = ~x; let t: Tag = y; return untag(t); }"
private def plusBody : String := "{ let x = 5; let y = x + 1; let t: Tag = y; return untag(t); }"
private def twiceBody : String := "{ let x = 5; let y = x + x; let t: Tag = y; return untag(t); }"
private def compareBody : String :=
  "{ let x = 5; let b: bool = x == 3; let t: Tag = x; return b ? untag(t) : 7; }"
private def compoundBody : String := "{ let x = 5; x += 1; let t: Tag = x; return untag(t); }"

private def operatorNotSupported (name : String) : ProgramCheckError → Bool
  | .inference { error := .operatorNotSupported found _, .. } => found == name
  | _ => false

private def compoundTargetNotSupported : ProgramCheckError → Bool
  | .inference { error := .compoundTargetNotSupported _ _ _, .. } => true
  | _ => false

private def noBuiltinInt : ProgramCheckError → Bool
  | .noSolution _ predicate => predicate.trait == .builtin .int
  | _ => false

/-- The Rust compiler gives 5 for I01 and M01, 7 for A01, I26 and G01, 2^256 − 1 for I28, 20 for
M04 and 3 for M05. It reports nontermination for A02, G02, M02 and M03 (`SC0410`), an unresolved
`uint8` for I27 and I29 (`SC0103`) and a type mismatch for I01 without an `Int` implementation
(`SC0201`). See `testDifferences` for R01 and R02. -/
private def testChecked : IO Unit := do
  expectResults "I01 a literal at a program's type"
    (workspace (tag ++ [fromC]) "{ let t: Tag = 5; return untag(t); }") [5, 5]
  expectRefused "I01 with no implementation of Int at Tag"
    (workspace tag "{ let t: Tag = 5; return untag(t); }") noBuiltinInt
  expectResults "A01 a fromInteger that fails above 9, at 7"
    (workspace (tag ++ fromChecked) "untag(7)") [7, 7]
  expectCompileRefused "A02 a fromInteger that fails above 9, at 20"
    (workspace (tag ++ fromChecked) "untag(20)") literalRunOutOfFuel
  -- I26's `fromInteger` returns `Box.B(7)`, a literal at `a`, which `Box<word>` makes `word`.
  expectResults "I26 a generic Int under where a: Int"
    (workspace (box "7") "{ let b: Box<word> = 5; return first(b); }") [7, 7]
  -- I27's returns `Box.B(300)`, which `Box<uint8>` puts out of `uint8`'s range, so the run of
  -- `5`'s `fromInteger` does not compile; I28's returns `Box.B(-1)`.
  expectCompileRefused "I27 a generic Int's literal at uint8, out of range"
    (workspace (box "300") "{ let b: Box<uint8> = 5; return 0; }") literalSliceNotRun
  expectResults "I28 a generic Int's negative literal at word"
    (workspace (box "-1") "{ let b: Box<word> = 5; return first(b); }") [maximum, maximum]
  -- I29's `lit` is the builtin's literal at `uint8`, which no run reaches.
  expectCompileRefused "I29 a generic function's literal at uint8, out of range"
    (workspace [literalAt "300"] "{ let x: uint8 = lit(); return 0; }") (literalOutOfRange 300)
  expectResults "G01 a generic function's literal at Tag"
    (workspace (tag ++ [fromC, literalAt "7"]) "untag(lit())") [7, 7]
  expectCompileRefused "G02 a generic function's literal at Tag, fromInteger fails"
    (workspace (tag ++ fromChecked ++ [literalAt "20"]) "untag(lit())") literalRunOutOfFuel
  expectResults "M01 a method's literal at Tag"
    (workspace (tag ++ [fromC] ++ bitNotReturning "5") notMethodBody) [5, 5]
  expectCompileRefused "M02 a method's literal at Tag, fromInteger fails"
    (workspace (tag ++ fromChecked ++ bitNotReturning "20") notMethodBody) literalRunOutOfFuel
  expectCompileRefused "M03 a generic method's literal at Tag2 and Tag, Tag's fromInteger fails"
    (workspace (tag ++ fromChecked ++ tag2 ++ boxedNot) twoBody) literalRunOutOfFuel
  expectResults "M04 a generic method's literal at Tag2 and Tag"
    (workspace (tag ++ [fromC] ++ tag2 ++ boxedNot) twoBody) [20, 20]
  -- M05's method is reached by no run, so its literal is in no plan.
  expectResults "M05 a method no run reaches, its literal's fromInteger failing"
    (workspace (tag ++ fromChecked ++ bitNotReturning "20") "untag(Tag.T(3))") [3, 3]

private def testDeferredOperators : IO Unit := do
  -- The Rust compiler refuses D01, D03, D06 and D08 (`SC0207`): no `BitNot`, `Add` or `Eq` at
  -- `Tag`.
  expectRefused "D01 a deferred ~ meets Tag, no BitNot"
    (workspace (tag ++ [fromC]) notBody) (operatorNotSupported "BitNot")
  expectRefused "D03 a deferred + meets Tag, no Add"
    (workspace (tag ++ [fromC]) plusBody) (operatorNotSupported "Add")
  expectRefused "D06 a deferred == meets Tag, no Eq"
    (workspace (tag ++ [fromC]) compareBody) (operatorNotSupported "Eq")
  expectRefused "D08 a deferred += meets Tag, no Add"
    (workspace (tag ++ [fromC]) compoundBody) compoundTargetNotSupported
  -- The Rust compiler accepts D02 with 105, D04 with 1006, D05 with 1010, D07 with 5, D11 with 1007
  -- and D12 with 5.
  expectResults "D02 a deferred ~ meets Tag, BitNot at Tag"
    (workspace (tag ++ [fromC] ++ bitNot) notBody) [105, 105]
  expectResults "D04 a deferred + meets Tag, Add at Tag"
    (workspace (tag ++ [fromC] ++ add) plusBody) [1006, 1006]
  expectResults "D05 a deferred x + x meets Tag, Add at Tag"
    (workspace (tag ++ [fromC] ++ add) twiceBody) [1010, 1010]
  expectResults "D07 a deferred == meets Tag, Eq at Tag"
    (workspace (tag ++ [fromC] ++ eq) compareBody) [5, 5]
  expectResults "D11 + with one operand already Tag, Add at Tag"
    (workspace (tag ++ [fromC] ++ add)
      "{ let t0: Tag = Tag.T(2); let x = 5; let y = x + t0; return untag(y); }") [1007, 1007]
  expectResults "D12 the literal meets Tag with no operator"
    (workspace (tag ++ [fromC]) "{ let x = 5; let t: Tag = x; return untag(t); }") [5, 5]

private def testDifferences : IO Unit := do
  -- The Rust compiler accepts D09 with 1006.
  expectRefused "D09 a deferred += meets Tag, Add at Tag"
    (workspace (tag ++ [fromC] ++ add) compoundBody) compoundTargetNotSupported
  -- The Rust compiler refuses D10 (`SC0207`, no `BitNot` without std).
  expectResults "D10 a deferred ~ meets word"
    (workspace (tag ++ [fromC]) "{ let x = 5; let y = ~x; let t: word = y; return t; }")
    [maximum - 5, maximum - 5]
  -- The Rust compiler also gives 3 for C09.
  expectResults "C09 a conditional's arms at Tag"
    (workspace (tag ++ [fromC]) "untag(true ? 3 : 4)") [3, 3]
  -- The Rust compiler refuses R01 and R02 during staging (`SC0409`). In Lean the literal's run
  -- calls the function that contains it. In R01 `helper` returns, and in R02 `main` recurses.
  expectResults "R01 a fromInteger that calls the literal's own function"
    (workspace (tag ++ fromHelper) "helper(0)") [5, 5]
  expectCompileRefused "R02 a fromInteger that calls main, whose literal calls it again"
    (workspace (tag ++ [fromMain]) "{ let t: Tag = 5; return untag(t); }") literalRunOutOfFuel

/-- `Label.tag` at each type in `types`, returning the value for `word` and 7 for the others. -/
private def tagged (types : List String) : List String :=
  "trait Label<a> { function tag(x: a) returns (word); }" :: types.map fun type =>
    s!"impl Label<{type}> \{ function tag(x: {type}) returns (word) \{ return " ++
      (if type == "word" then "x" else "7") ++ "; } }"

/-- The checker finds no implementation of `Label` at `uint256`. -/
private def noTagAtUint256 : ProgramCheckError → Bool
  | .noSolution _ predicate =>
      predicate.trait != .builtin .int && predicate.subject == TypeSystem.Ty.fixed .uint256
  | _ => false

/-- A literal that only a requirement constrains is `uint256` when `uint256` satisfies it, and
otherwise takes the one type that an implementation names and that has `Int`, as in the Rust
compiler. U01, U02, U04 and U05 give the Rust compiler's results; it refuses U03 (`SC0207`, with a
note that lists `word` and `uint8`). -/
private def testUniqueImplementation : IO Unit := do
  expectResults "U01 a literal whose only implementation is at word"
    (workspace (tagged ["word"]) "Label.tag(42)") [42, 42]
  expectResults "U02 a literal at uint256, which has an implementation"
    (workspace (tagged ["word", "uint256", "uint8"]) "Label.tag(42)") [7, 7]
  expectRefused "U03 a literal with implementations at word and uint8"
    (workspace (tagged ["word", "uint8"]) "Label.tag(42)") noTagAtUint256
  expectResults "U04 an implementation at a type without Int"
    (workspace (tagged ["word", "bool"]) "Label.tag(42)") [42, 42]
  expectResults "U05 a second requirement rules out uint8"
    (workspace (tagged ["word", "uint8"] ++ [
      "trait Other<a> { function other(x: a) returns (word); }",
      "impl Other<word> { function other(x: word) returns (word) { return x; } }",
      "function both<a>(x: a) returns (word) where a: Label, a: Other { return Other.other(x); }"])
      "both(42)") [42, 42]

def run : IO Unit := do
  testChecked
  testDeferredOperators
  testDifferences
  testUniqueImplementation
  IO.println ("literals at a program's type: results and refusals, the runs while " ++
    "compiling in functions and methods, the builtin's literal at a type parameter, the type of " ++
    "a unique implementation, and the differences GREEN")

end Tests.LiteralTargets
