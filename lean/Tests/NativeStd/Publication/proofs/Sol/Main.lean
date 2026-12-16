import SolcoreSource.Published

/-! Publication of a checked source project over the native std: a derived impl in a module with
a dispatch adapter, its methods' origins, a qualified constructor pattern, and the library's
identity, which pins the checked bytes and std.

Not in the default build. After `lake build SolcoreSourcePublished`, run from the repository root:

```
lake env lean \
  --load-dynlib=.lake/build/sourceChecker/solcore_x2dlean_Solcore_Frontend_StandardWorkspace_Command.dylib \
  Tests/NativeStd/Publication/proofs/Sol/Main.lean
```
-/

open Lean Elab Command Solcore.Prove.Load Solcore.Frontend Solcore.Frontend.SourceInference

solcore_load_project_source Sol.Main from "../../src/main.sol"
solcore_publish_project_source Sol.Main

-- The derived `Generic` impl has the writer's name although an adapter precedes it.
example : Sol.Main.main.Box.«impl#Generic».id.moduleId.library = .main := rfl

private def library (ns : Name) : CommandElabM Loaded := do
  let some lib := (libraries.getState (← getEnv)).find? (·.namespaceName == ns)
    | throwError "no library {ns}"
  return lib

/-- info: Box some (DerivedGeneric) -/
#guard_msgs in
run_cmd do
  let lib ← library `Sol.Main
  let some o := lib.library.origins["main:main.Box.impl#Generic.from"]? | throwError "no origin"
  logInfo m!"{o.item} {o.generated}"

-- The identity's hash is the SHA-256 of the checked file's path and digest and of std's identity.
/-- info: pinned -/
#guard_msgs in
run_cmd do
  let lib ← library `Sol.Main
  let std ← library `Sol.Std
  let bytes ← IO.FS.readFile "Tests/NativeStd/Publication/src/main.sol"
  let digest := StandardSources.hex (StandardSources.sha256 bytes.toUTF8)
  let text := s!"solcore-source/1\nmain\n{std.library.name}\n{std.library.hash}\nmain.sol\n{digest}\n"
  let expected := StandardSources.hex (StandardSources.sha256 text.toUTF8)
  logInfo (if lib.library.identity == ⟨"main", expected⟩ && std.library.hash.length == 64
    then "pinned" else m!"{repr lib.library.identity} {repr std.library.identity}")

private def patternSources (s : TypedSource) := s.nodes.flatMap fun
  | .statement { form := .matchWith m, .. } => m.cases.map (·.pattern.source)
  | _ => []

-- A qualified constructor pattern publishes the source a document's reader gives it.
example : patternSources Sol.Main.main.unwrap.source =
    [.constructor Solcore.Prove.Load.emptySpan none [] "Wrap" 1] := rfl
