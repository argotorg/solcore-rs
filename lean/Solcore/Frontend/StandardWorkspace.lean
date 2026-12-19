import Solcore.Frontend.StandardReach
import Solcore.Frontend.StandardSources
import Solcore.Frontend.StandardWorkspace.Manifest

/-! Full-source input to the native checker. Logical paths are relative to the
library root. Std and the application have distinct library identities. -/

namespace Solcore.Frontend.StandardWorkspace

open System

/-- All parsed standard modules and the export interfaces obtained from their declarations, and
the bytes they were parsed from. -/
structure Standard where
  files : List Syntax.ParsedFile
  interfaces : ProgramInterfaces
  /-- The sources `prepareStandard` was given, in its order: what std's checks read. -/
  sources : List Workspace.RawSourceFile := []

private def relativePath (root path : FilePath) : IO String := do
  unless root.components.isPrefixOf path.components do
    throw <| IO.userError s!"{path} is outside the source root {root}"
  return "/".intercalate (path.components.drop root.components.length)

private def modulePaths (root : FilePath) : IO (List String) := do
  let paths ← (← root.walkDir).toList.filterM fun p => do
    return p.extension == some "sol" && !(← p.isDir)
  return (← paths.mapM (relativePath root)).mergeSort

/-- Authenticate the complete path set and the bytes actually passed to the parser. -/
def readStandard (root : FilePath) : IO (List Workspace.RawSourceFile) := do
  let root ← IO.FS.realPath root
  let paths ← modulePaths root
  let expected := manifest.map Prod.fst
  unless paths == expected do
    throw <| IO.userError s!"std source set differs from the manifest at {root}: missing \
      {expected.filter (!paths.contains ·)}, unexpected {paths.filter (!expected.contains ·)}"
  manifest.mapM fun (path, digest) => do
    let bytes ← IO.FS.readBinFile (root / path)
    let actual := StandardSources.hex (StandardSources.sha256 bytes)
    unless actual == digest do
      throw <| IO.userError s!"{path}: expected std SHA-256 {digest}, read {actual}"
    let some content := String.fromUTF8? bytes | throw <| IO.userError s!"{path}: invalid UTF-8"
    return ⟨path, content⟩

/-- Give the existing parser a standard identity without running integer-profile reach analysis. -/
private def parseStandard (source : Workspace.RawSourceFile) : Except ProgramLoadError Syntax.ParsedFile := do
  let some path := Workspace.CanonicalSourcePath.parse source.path
    | throw (.workspace (.invalidExternalSourcePath "std" source.path))
  StandardReach.parseFile { id := ⟨.standard, path⟩, content := source.content }

/-- Parse the pinned files, include the native builtin sum, and resolve all standard interfaces. -/
def prepareStandard (sources : List Workspace.RawSourceFile) : Except (List ProgramLoadError) Standard := do
  let sum : Workspace.RawSourceFile := ⟨builtinSumPath ++ ".solc", builtinSumSource⟩
  let files ← ((sources ++ [sum]).mapM parseStandard).mapError ([·])
  let env ← (buildProgramEnvironment files).mapError (·.map .environment)
  let interfaces ← (buildProgramInterfaces env).mapError fun errors => [.imports errors]
  return ⟨files, interfaces, sources⟩

/-- Read all project modules in logical path order, including nested modules. -/
def readProject (sourceRoot entry : FilePath) : IO Workspace.RawWorkspace := do
  let root ← IO.FS.realPath sourceRoot
  let entry ← relativePath root (← IO.FS.realPath entry)
  let files ← (← modulePaths root).mapM fun (path : String) => do
    return ⟨path, ← IO.FS.readFile (root / path)⟩
  return ⟨entry, files, []⟩

/-- The project's files whose modules `entry` reaches through imports and re-exports, beside
`others`. The compiler reads only these, so a project file that nothing the entry reaches names is
neither checked nor published. -/
private def reached (own others : List Syntax.ParsedFile) (entry : Workspace.ModuleId) :
    Except (List ProgramLoadError) (List Syntax.ParsedFile) := do
  let environment ← (buildProgramEnvironment (own ++ others)).mapError (·.map .environment)
  let reachable := reachableProgramModules environment entry
  return own.filter fun file =>
    (workspaceModuleOfSyntaxSource? file.source).any reachable.contains

/-- Build the program environment from complete module interfaces before checking imports. Only
the project's files that the entry reaches (`reached`) are kept. -/
def load (raw : Workspace.RawWorkspace) (standard : Standard) : Except (List ProgramLoadError) LoadedProgram := do
  let workspace ← (Workspace.validate raw).mapError (·.map .workspace)
  let own ← (workspace.files.mapM StandardReach.parseFile).mapError ([·])
  let own ← reached own standard.files workspace.entry.toModuleId
  let sources := own ++ standard.files
  let environment ← (buildProgramEnvironment sources).mapError (·.map .environment)
  match programImportErrors environment workspace.entry.toModuleId with
  | [] => return ⟨workspace, sources, environment⟩
  | errors => throw [.imports errors]

/-- The project's own modules and declarations, without std's: the part a project check after a
checked std adds to std's environment. Only the files the entry reaches are kept (`reached`). Its
imports are checked with the whole program. -/
def loadOwn (raw : Workspace.RawWorkspace) :
    Except (List ProgramLoadError) (Workspace.ValidatedUserWorkspace × ProgramEnvironment) := do
  let workspace ← (Workspace.validate raw).mapError (·.map .workspace)
  let own ← (workspace.files.mapM StandardReach.parseFile).mapError ([·])
  let own ← reached own [] workspace.entry.toModuleId
  let environment ← (buildProgramEnvironment own).mapError (·.map .environment)
  return (workspace, environment)

/-- std's environment, and its root module `std`, where std checked alone is entered. -/
def Standard.environment (standard : Standard) :
    Except String (ProgramEnvironment × Workspace.ModuleId) := do
  let environment ← (buildProgramEnvironment standard.files).mapError reprStr
  let some root := environment.modules.find? fun m =>
      m.id.library == .standard && m.id.path.render == "std"
    | throw "std has no root module std"
  return (environment, root.id)

end Solcore.Frontend.StandardWorkspace
