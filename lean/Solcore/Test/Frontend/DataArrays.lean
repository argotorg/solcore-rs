import Solcore.Frontend.SourceCompiler

/-!
# Arrays held in data values

A memory array held in a struct's field or in an enum's payload is read, written and indexed once
the value is taken apart, as upstream reads it, and an array's other operations keep compiling
beside such a data type (`.upstream/lane-d-rows-8-13/data-arrays/probes/`). The compatible
compiler gives such a data type a placeholder helper and checks that a comparison reaches only data
types with their own helpers, so a data type that holds an array no longer refuses every comparison
of the program (`testCompiled`), and comparisons at two other data types and at `word` beside it
keep their results (`testComparisons`). A comparison that reaches one, a mapping keyed by such a
struct, stays refused while compiling, and so does an element written through a struct's field,
which waits for the place lowering to take a field before an element (`testRefused`). The
preparation itself is checked at `word` and at the struct (`testPrepare`).
-/

set_option autoImplicit false

namespace Tests.DataArrays

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- A body that starts with `{` is `main`'s statements, any other the expression it returns. -/
private def workspace (declarations : List String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := String.intercalate "\n"
        (["pragma solcore;", "import * from std;"] ++ declarations ++
          [s!"function main(a0: word) returns (word) " ++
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

private def holder : String := "struct Holder { xs: word[]; n: word; }"

/-- An array of three words whose element 1 is 5, and a `Holder` that holds it. -/
private def held : String :=
  "let xs: word[] = new word[](3); xs[1] = 5; let h: Holder = Holder(xs, 2);"

/-- The forms upstream accepts that read an array out of a data value, and the array operations
beside a struct that holds one, each at upstream's result. -/
private def testCompiled : IO Unit := do
  expectResults "D02 an element read through a struct's field" [holder]
    s!"\{ {held} return h.xs[1]; }" [5, 5]
  expectResults "D03 a struct's array field bound to a local" [holder]
    s!"\{ {held} let ys: word[] = h.xs; return ys[1]; }" [5, 5]
  expectResults "D04 an enum's array payload through a match" ["enum Box { B(word[]) }"]
    ("{ let xs: word[] = new word[](3); xs[1] = 5; let b: Box = Box.B(xs); " ++
      "match (b) { case Box.B(ys) { return ys[1]; } } }") [5, 5]
  expectResults "D05 a local array's element beside a struct holding an array" [holder]
    s!"\{ {held} return xs[1]; }" [5, 5]
  expectResults "D06 an element write beside it" [holder]
    s!"\{ {held} xs[2] = a0; return xs[2]; }" [9, maximum]
  expectResults "D07 toArray beside it" [holder]
    s!"\{ {held} let ys: word[] = toArray(xs[0:2]); return ys[1]; }" [5, 5]
  expectResults "D08 a memref beside it" [holder]
    s!"\{ {held} CanStore.store(lidx(xs, 1), 7); return CanStore.load(lidx(xs, 1)); }" [7, 7]
  expectResults "D09 a word-keyed mapping lookup beside it" [holder]
    s!"\{ {held} let m: mapping(word => word); m[3] = 4; return m[3]; }" [4, 4]

/-- Comparisons at two data types and at `word` beside a struct that holds an array, each at its
own digit of the result: a struct key's hit and miss, an enum key's hit at each constructor and a
miss, and an array's element. -/
private def testComparisons : IO Unit :=
  expectResults "D11 comparisons at two data types and at word beside a struct holding an array"
    [holder, "struct Pair { a: word; b: word; }", "enum Tag { T(word), U(bool) }"]
    (s!"\{ {held} let p: mapping(Pair => word); p[Pair(1, a0)] = 3; " ++
      "let t: mapping(Tag => word); t[Tag.T(a0)] = 4; t[Tag.U(true)] = 6; " ++
      "return xs[1] + 10 * p[Pair(1, a0)] + 100 * p[Pair(a0, 1)] + 1000 * t[Tag.T(a0)] + " ++
      "10000 * t[Tag.U(true)] + 100000 * t[Tag.U(false)]; }") [64035, 64035]

/-- A comparison that reaches an array stays refused while compiling, and so does an element written
through a struct's field, which upstream accepts: the place lowering takes an element after a local
only (`projectedAssignment`). -/
private def testRefused : IO Unit := do
  expectRefused "D01 an element written through a struct's field" [holder]
    "{ let h: Holder = Holder(new word[](3), 2); h.xs[1] = 5; return h.xs[1]; }" "compile"
  -- Its key comparison would compare the struct's array, which no helper does; upstream's newer
  -- pin refuses it too (`SC0406`).
  expectRefused "D10 a mapping keyed by a struct holding an array" [holder]
    s!"\{ {held} let m: mapping(Holder => word); m[h] = 4; return m[h]; }" "compile"

/-- The compatible catalog of `main`'s program, and the type of its first constructor's value. -/
private def catalogOf (declarations : List String) (body : String) :
    IO (Except String (SourceCoreCompatibleCatalog.Checked × TypeSystem.Ty)) := do
  let loaded ← match loadProgram (workspace declarations body) with
    | .ok loaded => pure loaded
    | .error _ => return .error "load"
  let program ← match checkLoadedProgram loaded 4096 with
    | .ok program => pure program
    | .error _ => return .error "check"
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let request ← match SourceProgramExecution.resolveSeed program seed with
    | .ok request => pure request
    | .error _ => return .error "seed"
  let plan ← match SourceSpecializationWorklist.run program [request] 1024 with
    | .ok (.complete plan) => pure plan
    | _ => return .error "plan"
  let nodes := (plan.specializations.map (·.function.typedBody)).flatMap (·.nodes)
  let types := (nodes.filterMap fun item => match item with
    | .expression node => some node.rawType
    | _ => none).filter SourceCoreDataCatalog.closed |>.eraseDups
  let constructed := nodes.findSome? fun item => match item with
    | .expression node => match node.form with
        | .constructor _ _ => some node.type
        | _ => none
    | _ => none
  let some dataType := constructed | return .error "constructor"
  match SourceCoreCompatibleCatalog.prepare program.signatures 4096 types [] with
  | .ok checked => return .ok (checked, dataType)
  | .error _ => return .error "catalog"

/-- `word`'s comparison is prepared beside a struct that holds an array, and the struct's own is
refused at the array's cell. -/
private def testPrepare : IO Unit := do
  match ← catalogOf [holder] "{ let h: Holder = Holder(new word[](3), 2); return h.n; }" with
  | .error stage => throw (IO.userError s!"P01: no catalog ({stage})")
  | .ok (checked, holderType) =>
      assertTrue (SourceCoreCompatibleDataEquality.prepare 4096 checked
          (.constructor (.builtin .word)) matches .ok _)
        "P01 word's comparison is prepared beside a struct holding an array"
      assertTrue (match SourceCoreCompatibleDataEquality.prepare 4096 checked holderType with
          | .error (.unsupportedCarrier (.cell _)) => true
          | _ => false)
        "P02 the struct's own comparison is refused at the array's cell"

def run : IO Unit := do
  testCompiled
  testComparisons
  testRefused
  testPrepare
  IO.println ("arrays held in data values: read and beside an array's operations and other comparisons, " ++
    "a write through a field and a key that holds one refused GREEN")

end Tests.DataArrays
