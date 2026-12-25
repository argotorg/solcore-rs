import Lean.CoreM
import Lean.Data.Json.Parser
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the files passed by `solcore prove` in the root package of the current workspace.
Run after the build, from the proof directory, with
`lake env lean -j1 --run PATH v1 FILE.lean ...`. -/

open Lean
open System (FilePath)

namespace ProjectProofs

def withSource (mod path : String) (act : IO α) : IO α := do
  try act
  catch err => throw <| IO.userError s!"{mod} ({path}): {err}"

/-- Only the Lake process loads the workspace. It prints one JSON string per target in order. -/
def queryOLeans (paths : List String) : IO (List String) := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let specs := paths.toArray.map fun path =>
    -- Lake treats leading '-', '@' and '+' specially in a target specification.
    let file :=
      if path.startsWith "-" || path.startsWith "@" || path.startsWith "+" then "./" ++ path
      else path
    file ++ ":olean"
  let out ← IO.Process.output {
    cmd := if lake.isEmpty then "lake" else lake
    args := #["query", "--no-build", "--json"] ++ specs
  }
  if out.exitCode != 0 then
    let msg := (out.stderr ++ "\n" ++ out.stdout).trimAscii.copy
    let detail := if msg.isEmpty then "" else s!": {msg}"
    throw <| IO.userError s!"lake query --no-build failed (exit {out.exitCode}){detail}"
  let lines := out.stdout.lines.toStringList
  unless lines.length == paths.length do
    throw <| IO.userError s!"lake query returned {lines.length} results for {paths.length} files"
  return lines

/-- Try each suffix as a module name. The unused prefix is its library directory.
`findOLean` can fail on an unknown prefix or return a path whose file is missing. -/
def resolveModule (olean : FilePath) : IO (Name × FilePath) := do
  unless olean.extension == some "olean" do
    throw <| IO.userError s!"expected an .olean path from lake query, got '{olean}'"
  let file ← realPathNormalized olean
  unless (← file.pathExists) do
    throw <| IO.userError s!"missing object file '{olean}'"
  let mut path := olean.withExtension ""
  let mut name := Name.anonymous
  let mut result : Option (Name × FilePath) := none
  repeat
    let some part := path.fileName | break
    let dir := path.parent.getD "."
    path := dir
    name := Name.mkSimple part ++ name
    let .ok found ← (findOLean name >>= realPathNormalized).toBaseIO | continue
    if found != file then continue
    if let some (other, _) := result then
      throw <| IO.userError s!"ambiguous module for '{olean}': {other} and {name}"
    result := some (name, ← realPathNormalized dir)
  let some resolved := result
    | throw <| IO.userError s!"no module on Lean's search path resolves to '{olean}'"
  return resolved

/-- The roots of the library's protected modules, the list `check-kernel.mjs` reads, as a test on
module names: a file names one module, a directory every module below it. -/
def readKernelRoots : IO (Name → Bool) := do
  let .ok (.arr entries) := Json.parse (include_str "kernel-roots.json")
    | throw <| IO.userError "cannot read kernel-roots.json: expected a JSON array of paths"
  if entries.isEmpty then throw <| IO.userError "kernel-roots.json lists no protected roots"
  let mut files : NameSet := {}
  let mut dirs : Array Name := #[]
  for entry in entries do
    let .str path := entry | throw <| IO.userError "expected a path in kernel-roots.json"
    let parts := (path.dropSuffix ".lean").copy.splitOn "/"
    if parts.any (·.isEmpty) then
      throw <| IO.userError s!"invalid path '{path}' in kernel-roots.json"
    let name := parts.foldl Name.mkStr Name.anonymous
    if path.endsWith ".lean" then files := files.insert name else dirs := dirs.push name
  return fun mod => files.contains mod || dirs.any (·.isPrefixOf mod.getPrefix)

structure Project where
  modules : Array (Name × String)
  names : NameSet
  libDirs : Array FilePath
  underProtectedRoot : Name → Bool

/-- The caller passes every project .lean file in the proof directory, including generated
loaders and files nothing imports, and has already built each one by its path. -/
def targets (paths : List String) : IO Project := do
  let underProtectedRoot ← readKernelRoots
  let lines ← withSource "<unresolved>" (", ".intercalate paths) do
    -- Under `lean --run` the executable itself supplies the fallback sysroot.
    let sysroot ← match ← IO.getEnv "LEAN_SYSROOT" with
      | some dir => pure (FilePath.mk dir)
      | none => getBuildDir
    initSearchPath sysroot
    queryOLeans paths
  let mut modules : Array (Name × String) := #[]
  let mut names : NameSet := {}
  let mut libDirs : Array FilePath := #[]
  for path in paths, line in lines do
    let (name, dir) ← withSource "<unresolved>" path do
      let .ok (.str file) := Json.parse line
        | throw <| IO.userError s!"expected a JSON path from lake query, got '{line}'"
      resolveModule (FilePath.mk file)
    if names.contains name then
      throw <| IO.userError s!"{name} ({path}): duplicate module {name}"
    modules := modules.push (name, path)
    names := names.insert name
    unless libDirs.contains dir do libDirs := libDirs.push dir
  return { modules, names, libDirs, underProtectedRoot }

abbrev Constants := Std.HashMap Name ConstantInfo

def sourceOf? (env : Environment) (n : Name) : Option EffectiveImport := do
  let idx ← env.getModuleIdxFor? n
  env.header.modules[idx.toNat]?

/-- A name alone would also match a project axiom with that spelling in a `prelude` file. -/
def allowed (env : Environment) (projects : NameSet) (n : Name) : Bool := Id.run do
  let some src := sourceOf? env n | return false
  if projects.contains src.module then return false
  return (src.module == `Init.Core && n == ``propext) ||
    (src.module == `Init.Prelude && (n == ``Classical.choice || n == ``Quot.sound))

def route (parents : Std.HashMap Name Name) (n : Name) : String := Id.run do
  let mut current := n
  let mut path := [toString n]
  for _ in [0:parents.size] do
    let some parent := parents[current]? | break
    if parent == current then break
    path := toString parent :: path
    current := parent
  return " -> ".intercalate path

/-- Share the walk across this module's theorems. Always inspect the actual local bodies
even when Lean merges duplicate theorem names during import. -/
def checkDependencies (env : Environment) (project : Project) (own : Constants)
    (roots : Array Name) : IO Unit := do
  let mut parents : Std.HashMap Name Name := {}
  let mut pending := roots
  for n in roots do parents := parents.insert n n
  let kernel := env.toKernelEnv
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    let some info := own[n]? <|> kernel.find? n
      | throw <| IO.userError s!"unresolved dependency: {route parents n}"
    -- The library's proof rules are certain only under its protected roots: another of its
    -- modules may store a declaration that the kernel never checked.
    unless own.contains n do
      let some src := sourceOf? env n
        | throw <| IO.userError s!"unresolved dependency: {route parents n}"
      let mod := src.module
      if mod.getRoot ∈ [`Solcore, `SolcoreSource, `Tests] && !project.names.contains mod &&
          !project.underProtectedRoot mod then
        throw <| IO.userError s!"dependency on a library module outside the protected roots \
          ({mod}): {route parents n}"
    if let .axiomInfo _ := info then
      -- A local axiom cannot acquire the origin of an imported namesake.
      if own.contains n || !allowed env project.names n then
        throw <| IO.userError s!"disallowed axiom {n}: {route parents n}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"unsafe or partial dependency: {route parents n}"
    for used in info.getUsedConstantsAsSet do
      unless parents.contains used do
        parents := parents.insert used n
        pending := pending.push used

/-- The replay implementation may reuse an imported theorem with the same signature.
Check the local proof of each such theorem under another name as well. -/
def replay (base : Environment) (own : Constants) : IO Unit := do
  let kernel ← base.toKernelEnv.replay own
  for (n, info) in own do
    let .thmInfo thm := info | continue
    let some (.thmInfo _) := base.toKernelEnv.find? n | continue
    let copy := `_solcore_recheck ++ n
    let decl := Declaration.thmDecl { thm with name := copy }
    if let .error ex := kernel.addDeclCore 0 0 decl none then
      let msg ← ex.toMessageData {} |>.toString
      throw <| IO.userError s!"while rechecking duplicate theorem '{n}': {msg}"

/-- Only a count or a fully rendered error leaves this check. `freeRegions` requires
the base to be the last environment and no other live references to imported objects. -/
@[noinline] def checkDeclarations (project : Project) (mod : Name) (base : Environment)
    (data : ModuleData) : IO Nat := do
  for imp in base.header.modules do
    if imp.module == mod then throw <| IO.userError "module in its own imports"
    if project.names.contains imp.module then continue
    let file ← realPathNormalized (← findOLean imp.module)
    if project.libDirs.any (fun dir => dir.components.isPrefixOf file.components) then
      throw <| IO.userError s!"unlisted project import {imp.module}"
  unless data.constNames.size == data.constants.size do
    throw <| IO.userError "inconsistent declaration counts"
  let kernel := base.toKernelEnv
  let mut own : Constants := {}
  let mut roots := #[]
  for n in data.constNames, info in data.constants do
    if info.name != n || own.contains n then
      throw <| IO.userError s!"inconsistent declaration {n}"
    -- Let replay compare theorem signatures. Check other collisions here because
    -- replay can skip declarations or reuse existing constants.
    if let some prev := kernel.find? n then
      unless info.isTheorem && prev.isTheorem do
        let some src := sourceOf? base n
          | throw <| IO.userError s!"inconsistent declaration {n}"
        throw <| IO.userError
          s!"import {mod} failed, environment already contains '{n}' from {src.module}"
    own := own.insert n info
    if let .thmInfo _ := info then roots := roots.push n
  checkDependencies base project own roots
  try replay base own
  catch err => throw <| IO.userError s!"kernel replay failed: {err}"
  return roots.size

@[noinline] unsafe def checkLoaded (project : Project) (mod : Name) (parts : Array ModuleData) :
    IO Nat := do
  let some header := parts[0]? | throw <| IO.userError "missing module data"
  let some data := parts.back? | throw <| IO.userError "missing module data"
  unless header.imports == data.imports do
    throw <| IO.userError s!"inconsistent imports for module {mod}"
  for imp in header.imports do
    if imp.module matches .anonymous then
      throw <| IO.userError "import failed, trying to import module with anonymous name"
    if imp.module == mod then throw <| IO.userError "module in its own imports"
  let (_, state) ← importModulesCore header.imports |>.run
  let base ← finalizeImport state header.imports {} 0 false false (isModule := true)
  let count ← checkDeclarations project mod base data
  base.freeRegions
  return count

unsafe def checkModule (project : Project) (mod : Name) (path : String) : IO Nat :=
  withSource (toString mod) path do
    let file ← findOLean mod
    unless (← file.pathExists) do
      throw <| IO.userError s!"object file '{file}' of module {mod} does not exist"
    let mut files := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if (← server.pathExists) then
      files := files.push server
      let priv := OLeanLevel.private.adjustFileName file
      if (← priv.pathExists) then
        files := files.push priv
    let (parts, regions) := (← readModuleDataParts files).unzip
    let count ← checkLoaded project mod parts
    regions.forRevM CompactedRegion.free
    return count

unsafe def check (paths : List String) : IO Unit := do
  let project ← targets paths
  let mut count := 0
  for (name, path) in project.modules do
    let k ← checkModule project name path
    count := count + k
  IO.println s!"solcore-proofs-v1 {project.modules.size} {count}"

end ProjectProofs

unsafe def main (args : List String) : IO UInt32 := do
  let "v1" :: first :: rest := args
    | IO.eprintln "usage: check-project-proofs.lean v1 FILE.lean ..."
      return 2
  unless Lean.versionString == "4.37.0" do
    IO.eprintln s!"expected Lean 4.37.0, found {Lean.versionString}"
    return 2
  try
    ProjectProofs.check (first :: rest)
    return 0
  catch err =>
    IO.eprintln s!"project proofs: {err}"
    return 1
