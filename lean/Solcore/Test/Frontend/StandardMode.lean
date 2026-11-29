import Solcore.Frontend.SourceCompiler
import Solcore.Frontend.StandardReach
import Solcore.Frontend.StandardSources

/-!
# Std mode's loading

Std mode loads std's integer modules as source, beside the workspace
(`StandardReach.loadProgramWith`), with only the declarations a program reaches; with no std source
the load is the ordinary one (`loadProgramWith_nil`). A small std of the same shape stands for std
here: a declaration that does not check refuses no program that does not reach it, and refuses one
that does (`testReach`); an implementation is kept when its trait and its subject are reached,
`std.X` names a loaded module, and a selected import keeps the name it selects
(`testImplementations`). The root's check is SHA-256 against the pin's digests
(`StandardSources.verify`), on the standard test vectors and on files that are not std
(`testDigests`). A name collection that runs out of fuel is seen, and the pinned std's modules,
where the pinned checkout is present, load within their fuel and beside a program
(`testDepth`).
-/

set_option autoImplicit false

namespace Tests.StandardMode

open Solcore Solcore.Frontend

private def assertTrue (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def maximum : Nat := 2 ^ 256 - 1

/-- A small std: `f` calls `g`, `broken` names nothing, `C` is implemented at `T` and at `word`. -/
private def standardRoot : Workspace.RawSourceFile := {
  path := "std.sol"
  content := "pragma solcore;\n" ++
    "export { f, g, broken, C, T(*), Add };\n" ++
    "function f(x: word) returns (word) { return g(x); }\n" ++
    "function g(x: word) returns (word) { return x; }\n" ++
    "function broken(x: word) returns (word) { return missingName(x); }\n" ++
    "trait C<a> { function c(x: a) returns (word); }\n" ++
    "enum T { T(word) }\n" ++
    "impl C<T> { function c(x: T) returns (word) { match (x) { case T(w) { return w; } } } }\n" ++
    "impl C<word> { function c(x: word) returns (word) { return x; } }\n" ++
    "trait Add<t> { function add(x: t, y: t) returns (t); }\n" ++
    "impl Add<word> { function add(x: word, y: word) returns (word) { return 5; } }\n" }

/-- A second std module, named `std.unsigned` as std's own is. -/
private def standardUnsigned : Workspace.RawSourceFile := {
  path := "unsigned.sol"
  content := "pragma solcore;\nexport { h };\nfunction h(x: word) returns (word) { return 7; }\n" }

private def standard : List Workspace.RawSourceFile := [standardRoot, standardUnsigned]

private def workspace (imports : String) (body : String) : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [
    { path := "main.solc", content := "pragma solcore;\n" ++ imports ++
        "\nfunction main(a0: word) returns (word) { return " ++ body ++ "; }\n" }]
  externalLibraries := []
}

private def options : SourceCompiler.Options :=
  {checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024}

/-- The function `main` loaded with `std`, checked, compiled and run at each input, or the stage
that refused it. -/
private def runLoaded (raw : Workspace.RawWorkspace)
    (load : Workspace.RawWorkspace → Except (List ProgramLoadError) LoadedProgram) :
    IO (Except String (List Nat)) := do
  let loaded ← match load raw with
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

private def runMain (raw : Workspace.RawWorkspace) (std : List Workspace.RawSourceFile) :
    IO (Except String (List Nat)) :=
  runLoaded raw (StandardReach.loadProgramWith · std)

private def expectResults (label : String) (raw : Workspace.RawWorkspace)
    (std : List Workspace.RawSourceFile) (expected : List Nat) : IO Unit := do
  let found ← runMain raw std
  assertTrue (match found with | .ok results => results == expected | .error _ => false)
    s!"{label}: expected {expected}, got {(reprStr found).take 600}"

/-- The workspace loads with `std` and the checker refuses it. -/
private def expectRefused (label : String) (raw : Workspace.RawWorkspace)
    (std : List Workspace.RawSourceFile) : IO Unit :=
  match StandardReach.loadProgramWith raw std with
  | .error _ => pure ()
  | .ok loaded => match checkLoadedProgram loaded 4096 with
    | .ok _ => throw (IO.userError s!"{label}: accepted")
    | .error _ => pure ()

/-- The names the kept declarations of `std`'s parsed files declare, for the program `raw`. -/
private def keptNames (raw : Workspace.RawWorkspace) : IO (List String) := do
  let loaded ← match StandardReach.loadProgramWith raw standard with
    | .ok loaded => pure loaded
    | .error errors => throw (IO.userError s!"not loaded: {reprStr errors}")
  return (loaded.sources.filter fun file => match file.source.origin with
      | .standard => true
      | _ => false).flatMap fun file =>
    file.items.flatMap fun item => match item.value with
      | .impl declaration =>
          [s!"impl {declaration.value.traitName.value}<" ++
            (match declaration.value.headArguments.elements.head.value with
              | .named name _ => name.value.components.head.value
              | _ => "?") ++ ">"]
      | value => StandardReach.declares value

private def std : String := "import * from std;"

def testReach : IO Unit := do
  expectResults "f reaches g, not broken" (workspace std "f(a0)") standard [9, maximum]
  expectRefused "broken reached" (workspace std "broken(a0)") standard
  expectRefused "f without std's sources: only std's names" (workspace std "f(a0)") []
  let kept ← keptNames (workspace std "f(a0)")
  assertTrue (kept.contains "f" && kept.contains "g" && !kept.contains "broken" &&
    !kept.contains "C")
    s!"kept for f: {kept}"
  assertTrue (StandardReach.loadProgramWith (workspace std "a0") [] |>.isOk)
    "no std source: the ordinary load"

def testImplementations : IO Unit := do
  let atWord ← keptNames (workspace std "C.c(a0)")
  assertTrue (atWord.contains "impl C<word>" && !atWord.contains "impl C<T>")
    s!"kept for C at word: {atWord}"
  expectResults "C.c at word" (workspace std "C.c(a0)") standard [9, maximum]
  let atT ← keptNames (workspace std "C.c(T(a0))")
  assertTrue (atT.contains "impl C<T>" && atT.contains "T") s!"kept for C at T: {atT}"
  expectResults "C.c at T" (workspace std "C.c(T(a0))") standard [9, maximum]
  expectResults "std.unsigned names the loaded module"
    (workspace "import { h } from std.unsigned;" "h(a0)")
    standard [7, 7]
  expectResults "an unused selected import keeps its name"
    (workspace "import { h } from std.unsigned;" "a0")
    standard [9, maximum]

/-- A program that imports no std module loads none of std: its `+` at `word` is the builtin's,
though the std beside it implements `Add` at `word`. -/
def testModules : IO Unit := do
  let raw : Workspace.RawWorkspace := {
    entry := "main.solc"
    mainSources := [{ path := "main.solc", content :=
      "pragma solcore;\nfunction main(a0: word) returns (word) { return a0 + 1; }\n" }]
    externalLibraries := [] }
  expectResults "no std import: std mode loads none of std" raw standard [10, 0]
  let loaded ← match StandardReach.loadProgramWith raw standard with
    | .ok loaded => pure loaded
    | .error errors => throw (IO.userError s!"not loaded: {reprStr errors}")
  assertTrue (loaded.sources.all fun file => match file.source.origin with
    | .standard => false
    | _ => true) "no std module is loaded"

/-- A batch: std parsed once, then each program loaded beside it (`loadProgramWithParsed`), with
the results of loading each with std's sources (`loadProgramWith`); a refused program refuses no
other. -/
def testBatch : IO Unit := do
  let parsed ← match standard.mapM StandardReach.parseStandard with
    | .ok parsed => pure parsed
    | .error error => throw (IO.userError s!"the small std: {reprStr error}")
  let programs := [("f", workspace std "f(a0)", some [9, maximum]),
    ("broken", workspace std "broken(a0)", none),
    ("C.c at T", workspace std "C.c(T(a0))", some [9, maximum])]
  for (label, raw, expected) in programs do
    let batched ← runLoaded raw (StandardReach.loadProgramWithParsed · parsed)
    let alone ← runMain raw standard
    assertTrue (reprStr batched == reprStr alone)
      s!"batch {label}: {reprStr batched} alone {reprStr alone}"
    match expected, batched with
    | some results, .ok found => assertTrue (found == results) s!"batch {label}: {found}"
    | none, .error _ => pure ()
    | _, _ => throw (IO.userError s!"batch {label}: {(reprStr batched).take 400}")

def testDigests : IO Unit := do
  let digest := fun (text : String) => StandardSources.hex (StandardSources.sha256 text.toUTF8)
  assertTrue (digest "abc" ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "abc"
  assertTrue (digest "" ==
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") "empty"
  assertTrue (digest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") "two blocks"
  assertTrue (StandardSources.integerModulePaths ==
    ["std.sol", "unsigned.sol", "signed.sol", "unchecked/unsigned.sol", "unchecked/signed.sol"])
    "std's integer modules"
  assertTrue (match StandardSources.verify [] with
    | .error (.missing "std.sol") => true | _ => false) "an empty root"
  assertTrue (match StandardSources.verify
      (StandardSources.integerModulePaths.map fun path => (path, "pragma solcore;\n".toUTF8)) with
    | .error (.digestMismatch "std.sol" _ _) => true | _ => false) "a root that is not std"

/-- Std at the pin, where the retained checkout is present. -/
private def pinnedRoot : System.FilePath := ".upstream/solcore-rs-20261116/std"

def testDepth : IO Unit := do
  let some path := Workspace.CanonicalSourcePath.parse "deep.solc"
    | throw (IO.userError "deep.solc is no source path")
  let deep := "pragma solcore;\nfunction f(x: word) returns (word) { return ((((x)))); }\n"
  let file : Workspace.WorkspaceFile := { id := { library := .main, path }, content := deep }
  let parsed ← match StandardReach.parseFile file with
    | .ok parsed => pure parsed
    | .error error => throw (IO.userError s!"not parsed: {reprStr error}")
  assertTrue (StandardReach.depthExhausted? parsed (fun _ => 3)).isSome "a short fuel is seen"
  assertTrue (StandardReach.depthExhausted? parsed).isNone "the item's own fuel suffices"
  if ← pinnedRoot.pathExists then
    let files ← StandardSources.integerModulePaths.mapM fun (path : String) => do
      return (path, ← IO.FS.readBinFile (pinnedRoot / System.FilePath.mk path))
    let sources ← match StandardSources.verify files with
      | .ok sources => pure sources
      | .error error => throw (IO.userError s!"the pinned std: {reprStr error}")
    let started ← IO.monoMsNow
    let parsed ← match sources.mapM StandardReach.parseStandard with
      | .ok parsed => pure parsed
      | .error error => throw (IO.userError s!"the pinned std: {reprStr error}")
    let parsedAt ← IO.monoMsNow
    let first ← runLoaded (workspace std "a0") (StandardReach.loadProgramWithParsed · parsed)
    let firstAt ← IO.monoMsNow
    let later ← runLoaded (workspace "import { uint8 } from std.unsigned;" "a0")
      (StandardReach.loadProgramWithParsed · parsed)
    let laterAt ← IO.monoMsNow
    assertTrue (match first, later with
      | .ok results, .ok results' => results == [9, maximum] && results' == [9, maximum]
      | _, _ => false)
      s!"programs beside the pinned std: {(reprStr first).take 300} {(reprStr later).take 300}"
    let parse := parsedAt - started
    IO.println (s!"std mode's batch over the pinned std: parsed once in {parse} ms, " ++
      s!"a first program in {firstAt - parsedAt} ms and a later one in {laterAt - firstAt} ms")
  else
    IO.println "std mode's depth: the pinned checkout is absent, so the pinned std is not loaded"

def run : IO Unit := do
  testReach
  testImplementations
  testModules
  testBatch
  testDigests
  testDepth
  IO.println
    "std mode's loading: reach, implementations, std.X, modules, batches, digests, depth GREEN"

end Tests.StandardMode
