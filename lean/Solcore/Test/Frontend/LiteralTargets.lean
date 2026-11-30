import Solcore.Frontend.SourceCompiler

/-!
# Literals at a program's type

A literal whose open target finalization closes at a program's type is the literal that type's
`fromInteger` makes (`ExpressionForm.fromIntegerLiteral`), as upstream calls `Int.fromInteger`
there. The checker accepts it where an implementation of the builtin `Int` proves its requirement
and refuses it where none does. The compiler lowers it as a call of that `fromInteger` on its
signed value, with upstream's results, and runs the call once while compiling, so a `fromInteger`
that fails on the literal refuses the program, as upstream refuses it (`testChecked`). A literal
whose run cannot be made, as a method's cannot, is refused while compiling too. A literal at a
type parameter that a builtin integer type instantiates is that type's builtin literal, refused
while compiling out of the type's range. A trait-free operator that waited for such a literal is
refused with its trait's or function's name at the type (`validateDeferredOperator`), as upstream
finds no implementation of the trait there, and one whose trait the program declares is that
trait's method (`testDeferredOperators`). Each case is a source upstream's pinned checker was
probed with (`.upstream/int-survey/literal-unit/`, `.upstream/literal-unit/i24-analog-r1/`,
`.upstream/literal-unit/probe-unit3.py`).

The differences from upstream (`testDifferences`):
- D09, `x += 1` with `Add` at the type, is refused (`compoundTargetNotSupported`), where upstream
  accepts it with 1006: Lean takes a compound assignment as the builtin, always.
- D10, `~x` meeting `word` with no `BitNot`, is accepted with 2^256 − 6, where upstream refuses it
  (`SC0207`): Lean's builtin `~` at `word` needs no trait, as before.
- C09, a conditional whose arms are literals at the type (`untag(true ? 3 : 4)`), is accepted with
  3, where upstream refuses it (`SC0201`, expected numeric): Lean types each arm at the expected
  type.
- M01, a method's literal at the type, is refused while compiling, where upstream accepts it with
  5: Lean cannot run a method's literal while compiling, as no slice can stand for a method, and a
  literal whose run is not made is refused.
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

/-- The literal's run while compiling runs out of fuel, as upstream's does not terminate
(`SC0410`). -/
private def literalRunOutOfFuel : SourceCoreCompiler.Error → Bool
  | .fromIntegerLiteral _ _ (.outOfFuel _) => true
  | _ => false

/-- A method's literal, whose run is not made, is refused while compiling. -/
private def methodLiteralNotRun : SourceCoreCompiler.Error → Bool
  | .fromIntegerLiteral _ _ (.notRun .method) => true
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

/-- Upstream accepts I01 with 5, A01 with 7, I26 with 7, I28 with 2^256 − 1 and G01 with 7, and
refuses A02, G02 and M02, whose `fromInteger` does not terminate at 20 (`SC0410`), I27 and I29,
whose `uint8` it has only with std (`SC0103`), and I01 without an implementation (`SC0207`). -/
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
  -- Lean refuses M02 as a method's literal, whose run is not made.
  expectCompileRefused "M02 a method's literal at Tag, fromInteger fails"
    (workspace (tag ++ fromChecked ++ bitNotReturning "20") notMethodBody) methodLiteralNotRun

private def testDeferredOperators : IO Unit := do
  -- Upstream refuses D01, D03, D06 and D08 (`SC0207`): no `BitNot`, `Add` or `Eq` at `Tag`.
  expectRefused "D01 a deferred ~ meets Tag, no BitNot"
    (workspace (tag ++ [fromC]) notBody) (operatorNotSupported "BitNot")
  expectRefused "D03 a deferred + meets Tag, no Add"
    (workspace (tag ++ [fromC]) plusBody) (operatorNotSupported "Add")
  expectRefused "D06 a deferred == meets Tag, no Eq"
    (workspace (tag ++ [fromC]) compareBody) (operatorNotSupported "Eq")
  expectRefused "D08 a deferred += meets Tag, no Add"
    (workspace (tag ++ [fromC]) compoundBody) compoundTargetNotSupported
  -- Upstream accepts D02 with 105, D04 with 1006, D05 with 1010, D07 with 5, D11 with 1007 and D12
  -- with 5.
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
  -- Upstream accepts D09 with 1006.
  expectRefused "D09 a deferred += meets Tag, Add at Tag"
    (workspace (tag ++ [fromC] ++ add) compoundBody) compoundTargetNotSupported
  -- Upstream refuses D10 (`SC0207`, no `BitNot` without std).
  expectResults "D10 a deferred ~ meets word"
    (workspace (tag ++ [fromC]) "{ let x = 5; let y = ~x; let t: word = y; return t; }")
    [maximum - 5, maximum - 5]
  -- Upstream refuses C09 (`SC0201`).
  expectResults "C09 a conditional's arms at Tag"
    (workspace (tag ++ [fromC]) "untag(true ? 3 : 4)") [3, 3]
  -- Upstream accepts M01 with 5.
  expectCompileRefused "M01 a method's literal at Tag"
    (workspace (tag ++ [fromC] ++ bitNotReturning "5") notMethodBody) methodLiteralNotRun

def run : IO Unit := do
  testChecked
  testDeferredOperators
  testDifferences
  IO.println ("literals at a program's type: upstream's results and refusals, the runs while " ++
    "compiling, a method's literal refused, the builtin's literal at a type parameter, and the " ++
    "differences GREEN")

end Tests.LiteralTargets
