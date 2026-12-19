import SolcoreSource.Published

/-! Publication of a checked source project over the native std: a derived impl in a module with
a dispatch adapter, its methods' origins, a qualified constructor pattern, the library's
identity, which pins the checked bytes and std, and a contract: its members, generated bodies and
metadata, under the names and with the metadata the compiler's writer gives the same source.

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

private def nameOf (lib : Loaded) (id : Solcore.Resolved.DeclarationId) : String :=
  ((lib.library.ids.find? (·.2.2 == id)).map (·.1)).getD "?"

-- The contract's metadata, as the writer's document for the same source gives it.
/--
info: main:main.Input
fields: total main:main.Input.total.ref
constructor: some (main:main.Input.constructor)
deploy: main:main.Input.$solcore$constructor$start
runtime: some (main:main.Input.$solcore$dispatch$main)
methods: take main:main.Input.take 0x0186e817 take((uint256,bool)) false, add main:main.Input.add 0x1003e2d2 add(uint256) false
fallback: none
source functions: take, add, reset
-/
#guard_msgs in
run_cmd do
  let lib ← library `Sol.Main
  let [c] := lib.library.contracts.toList | throwError "expected one contract"
  let name := nameOf lib
  let fields := ", ".intercalate (c.fields.map fun f => s!"{f.name} {name f.ref}")
  let methods := ", ".intercalate (c.methods.map fun m =>
    s!"{m.name} {name m.function} {m.selector} {m.signature} {m.payable}")
  logInfo m!"{c.name}\nfields: {fields}\nconstructor: {c.constructor.map name}\n\
    deploy: {name c.deploy}\nruntime: {c.runtime.map name}\nmethods: {methods}\n\
    fallback: {c.fallback.map (name ·.function)}\n\
    source functions: {", ".intercalate (c.sourceFunctions.map (·.1))}"

example : Sol.Main.main.Input.contract.name = "main:main.Input" := rfl

-- Every function the writer's document has is published with a body, the contract's included.
/-- info: [] -/
#guard_msgs in
run_cmd do
  let lib ← library `Sol.Main
  let written := ["main:main.impl#SigString<DispatchNameTy_Input_take>.sigStr",
    "main:main.impl#SigString<DispatchNameTy_Input_add>.sigStr", "main:main.Input.total.ref",
    "main:main.Input.take", "main:main.Input.add", "main:main.Input.reset",
    "main:main.Input.constructor",
    "main:main.Input.$solcore$constructor$copy_arguments_for_constructor",
    "main:main.Input.$solcore$constructor$start", "main:main.Input.$solcore$dispatch$adapter$take",
    "main:main.Input.$solcore$dispatch$main", "main:main.unwrap", "main:main.Box.impl#Generic.from",
    "main:main.Box.impl#Generic.to"]
  let bodies := lib.definitions.toList ++ lib.methods.toList
  logInfo m!"{written.filter (!bodies.contains ·)}"

-- Generated bodies have the writer's origins: the item they are generated from and their kind.
/--
info: main:main.Input.add: Input.add none
main:main.Input.total.ref: Input.total (some fieldRef)
main:main.Input.$solcore$dispatch$main: Input (some ContractDispatchMain)
main:main.Input.$solcore$dispatch$adapter$take: Input (some ContractDispatchAdapter)
main:main.impl#SigString<DispatchNameTy_Input_add>.sigStr: Input (some ContractDispatchSigStringMethod)
-/
#guard_msgs in
run_cmd do
  let lib ← library `Sol.Main
  let names := ["main:main.Input.add", "main:main.Input.total.ref",
    "main:main.Input.$solcore$dispatch$main", "main:main.Input.$solcore$dispatch$adapter$take",
    "main:main.impl#SigString<DispatchNameTy_Input_add>.sigStr"]
  let lines := names.map fun n => match lib.library.origins[n]? with
    | some o => s!"{n}: {o.item} {o.generated}"
    | none => s!"{n}: no origin"
  logInfo m!"{"\n".intercalate lines}"
