import Solcore.Frontend.SourceCompiler

/-!
# An element written through a field

An element of a memory array that a struct's field holds is written through the field,
`h.xs[i] = v`, as in the Rust compiler: the compatible compiler reads the fields on the root's
value, which reach the array, a reference, and writes the element on it, so nothing is written back
to the struct. A nested field, the field of an enum's payload that a match takes, a compound
assignment, an in-place `~`, a nested array, a callee's parameter and a `for` header's update write
it too, and the write is seen through every other reference to the array: the array's own local, a
copy of the struct taken before, and the caller of a function that wrote it (`testWritten`). An
uninitialized root faults when the write runs, and a field holding a slice is read but not written,
as the Rust compiler refuses it (`SC0201`) (`testRefused`).
-/

set_option autoImplicit false

namespace Tests.FieldElementWrites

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

/-- Each write through a field, with the Rust compiler's result. -/
private def testWritten : IO Unit := do
  expectResults "F01 an element written and read through a struct's field" [holder]
    "{ let h: Holder = Holder(new word[](3), 2); h.xs[1] = a0; return h.xs[1]; }" [9, maximum]
  expectResults "F02 through a nested field"
    ["struct Inner { xs: word[]; }", "struct Outer { i: Inner; n: word; }"]
    "{ let o: Outer = Outer(Inner(new word[](3)), 2); o.i.xs[1] = 5; return o.i.xs[1]; }" [5, 5]
  expectResults "F03 through the field of an enum's payload taken by a match"
    [holder, "enum Box { B(Holder) }"]
    ("{ let b: Box = Box.B(Holder(new word[](3), 2)); " ++
      "match (b) { case Box.B(h) { h.xs[1] = 5; return h.xs[1]; } } }") [5, 5]
  expectResults "F04 a compound assignment through a field" [holder]
    s!"\{ {held} h.xs[1] += a0; return h.xs[1]; }" [14, 4]
  expectResults "F05 an in-place ~ through a field" [holder]
    "{ let h: Holder = Holder(new word[](3), 2); h.xs[1] ~=; return h.xs[1]; }" [maximum, maximum]
  expectResults "F06 seen through the array's own local" [holder]
    "{ let xs: word[] = new word[](3); let h: Holder = Holder(xs, 2); h.xs[1] = a0; return xs[1]; }"
    [9, maximum]
  expectResults "F07 seen through a copy of the struct taken before" [holder]
    "{ let h: Holder = Holder(new word[](3), 2); let g: Holder = h; h.xs[1] = 5; return g.xs[1]; }"
    [5, 5]
  expectResults "F08 an element of a nested array" ["struct M { xss: word[][]; n: word; }"]
    ("{ let m: M = M(new word[][](2), 1); m.xss[0] = new word[](3); m.xss[0][1] = 5; " ++
      "return m.xss[0][1]; }") [5, 5]
  expectResults "F09 through a callee's parameter, seen by the caller"
    [holder, "function set(h: Holder) returns (word) { h.xs[1] = 5; return 0; }"]
    ("{ let xs: word[] = new word[](3); let h: Holder = Holder(xs, 2); " ++
      "let z: word = set(h); return xs[1]; }")
    [5, 5]
  expectResults "F10 in a for header's update" [holder]
    ("{ let h: Holder = Holder(new word[](3), 2); " ++
      "for (let j: word = 0; j < 3; h.xs[0] += 2) { j = j + 1; } return h.xs[0]; }") [6, 6]
  expectResults "F11 a field holding a slice, read" ["struct V { s: arraySlice<word[]>; n: word; }"]
    "{ let xs: word[] = new word[](3); xs[1] = 5; let v: V = V(xs[0:3], 1); return v.s[1]; }" [5, 5]

/-- What stays refused, or faults. -/
private def testRefused : IO Unit := do
  -- Lean faults on the write. The Rust compiler rejects the unassigned root `h` (`SC0250`).
  expectRefused "F12 an uninitialized root" [holder]
    "{ let h: Holder; h.xs[1] = 5; return 0; }" "run"
  -- A slice is read-only: the Rust compiler refuses the write (`SC0201`).
  expectRefused "F13 a field holding a slice, written"
    ["struct V { s: arraySlice<word[]>; n: word; }"]
    "{ let xs: word[] = new word[](3); let v: V = V(xs[0:3], 1); v.s[1] = 7; return xs[1]; }"
    "check"

def run : IO Unit := do
  testWritten
  testRefused
  IO.println ("an element written through a field: nested, through a match, compound, in a header, " ++
    "seen through the array, and a slice's field refused GREEN")

end Tests.FieldElementWrites
