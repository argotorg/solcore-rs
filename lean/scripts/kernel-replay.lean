import Lean.Replay

/-! Replay built modules through Lean's kernel, as the toolchain's `leanchecker` does, for an
explicit list of modules and with a bounded number of workers:
`lake env lean --run scripts/kernel-replay.lean [-jN] MODULE…`.

Each module's own declarations are added again, with the kernel's checking on, to the environment
its imports give, so a declaration that an option let past the kernel when the module was built
fails here. `leanchecker` takes module name prefixes and replays every `.olean` the search path
holds under them, also those of modules that no longer have a source; this takes the names as
given. `Solcore.Test.ProofPolicy` holds a theorem added with checking off, so it fails here on
purpose. -/

open Lean

/-- Replay the declarations of `module` on the environment of its imports. -/
unsafe def replayModule (module : Name) : IO Unit := do
  let file ← findOLean module
  unless (← file.pathExists) do
    throw <| IO.userError s!"object file '{file}' of module {module} does not exist"
  let mut files := #[file]
  let server := OLeanLevel.server.adjustFileName file
  if (← server.pathExists) then
    files := files.push server
    let privateFile := OLeanLevel.private.adjustFileName file
    if (← privateFile.pathExists) then
      files := files.push privateFile
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (data, _) := parts[0]
  let (_, state) ← importModulesCore data.imports |>.run
  let env ← finalizeImport state data.imports {} 0 false false (isModule := true)
  let mut constants := {}
  for name in parts[parts.size - 1].1.constNames, info in parts[parts.size - 1].1.constants do
    constants := constants.insert name info
  let replayed ← env.toKernelEnv.replay constants
  (Environment.ofKernelEnv replayed).freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (flags, names) := args.partition (·.startsWith "-j")
  let workers := (flags.head?.bind (·.drop 2 |>.toNat?)).getD 2
  let modules := names.map String.toName |>.toArray
  let start ← IO.monoMsNow
  let next ← IO.mkRef 0
  let failures ← IO.mkRef (#[] : Array String)
  let worker : IO Unit := do
    repeat
      let index ← next.modifyGet fun index => (index, index + 1)
      if h : index < modules.size then
        try replayModule modules[index]
        catch error => failures.modify (·.push s!"{modules[index]}: {error}")
      else break
  let tasks ← (List.range workers).mapM fun _ => IO.asTask worker .dedicated
  for task in tasks do
    if let .error error := task.get then failures.modify (·.push s!"worker: {error}")
  let failed ← failures.get
  for failure in failed do IO.eprintln failure
  IO.println s!"kernel replay: {modules.size - failed.size} of {modules.size} modules replayed \
    in {((← IO.monoMsNow) - start) / 1000} s with {workers} workers"
  return if failed.isEmpty then 0 else 1
