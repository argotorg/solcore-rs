import Solcore.Prove.Load.Native
import Solcore.Prove.Load.SourcePrelude.Data
import Solcore.Prove.Load.NativeNames
import Solcore.Frontend.StandardSources
import Solcore.Frontend.StandardWorkspace.Command
import Solcore.Prove.Load.SourcePrelude.Labels
import Solcore.Prove.Load.SourcePrelude.Contracts

namespace Solcore.Prove.Load.SourcePrelude
open Lean Elab Command Frontend

/-- Form the rule view before checking bodies and pinning native method headers. -/
def prepareSignatures (base : Loaded) (source : ProgramSignatures) : CommandElabM ProgramSignatures := do
  let inherited := (← Load.prefixEntries (some base)).toList.flatMap fun lib =>
    lib.implementations.toList.map Prod.snd
  return withInheritedImplementations inherited source

/-- Publish a source layer with the invocation dictionaries its checked evidence selected.
The common publisher supplies all inherited manifests before checking admission. -/
def publishChecked (id : Ident) (info : FragmentInfo) (checked : CheckedProgram)
    (base : Loaded) (directory : Option System.FilePath := none) : CommandElabM Unit :=
  Load.publishChecked id info checked (some base) directory fun fragment inherited =>
    extendFragment fragment (inherited.toList.flatMap (·.ids.toList))

/-- Scope a fragment by its declarations' modules, in the order of their paths, when none of
them holds an identity of the libraries under it; otherwise keep its declarations' scope. The
modules and the key stride are of every identity the program's catalog and bodies hold, named or
not (a derived implementation is numbered after its module's items). -/
def withOwnModules (fragment : Fragment) (inherited : List Workspace.ModuleId) : Fragment :=
  let program := fragment.program
  let s := program.signatures
  let ids := fragment.names.declarations.toList.map (·.2.2) ++ s.functions.map (·.id) ++
    s.traits.map (·.id) ++ s.implementations.map (·.id) ++ s.dataTypes.map (·.id) ++
    s.contracts.map (·.id) ++ program.functions.map (·.body.owner) ++
    program.methods.map (·.id.implementation)
  let modules := ids.foldl (fun ms (id : Resolved.DeclarationId) =>
    if ms.contains id.moduleId then ms else ms ++ [id.moduleId]) []
  if modules.any inherited.contains then fragment else
  let modules := modules.mergeSort fun a b => a.path.render ≤ b.path.render
  let stride := ids.foldl (fun n (id : Resolved.DeclarationId) => max n (id.declarationIndex + 1)) 1
  { fragment with scope := .modules modules stride }

/-- The impls the checked program's modules derive, under the names the compiler's writer gives
them (`NativeNames.generatedImpls`): each module is prepared again as the check prepared it
(`FullSource.Derived.derived`), which allocates the same identities. -/
def derivedNames (checked : CheckedProgram) (own : Resolved.DeclarationId → Bool) :
    List NativeNames.Generated :=
  let environment := checked.environment
  -- The catalog the check prepared against: without the declarations it derived, which are
  -- numbered after their module's items.
  let written := fun (id : Resolved.DeclarationId) =>
    (environment.modules.find? (·.id == id.moduleId)).all fun m =>
      id.declarationIndex < m.source.items.length
  let signatures := { checked.signatures with
    implementations := checked.signatures.implementations.filter (written ·.id) }
  match (environment.builtinTypesNamed "sum").head? with
  | none => []
  | some sum => environment.modules.flatMap fun module =>
    if !FullSource.Derived.derives module then [] else
    -- Prepared as `FullSource.Derived.derived` prepares it, so that each identity is the one the
    -- check gave the declaration: dispatch adapters come before the `Generic` rows.
    match Prepared.prepareModule module with
    | .error _ => []
    | .ok prepared =>
      match Prepared.Dispatch.withAdapters prepared environment with
      | .error _ => []
      | .ok prepared =>
        match prepared.withGenerics environment signatures sum.id with
        | .error _ => []
        | .ok prepared =>
          match prepared.withDerivedAbi environment with
          | .error _ => []
          | .ok complete => (NativeNames.generatedImpls complete).filter (own ·.id)

/-- The labels and literal constants of the bodies of `checked` that `own` accepts, resolved as
the SAIL reader resolves them (`Labels.resolveBody`), by published name: the resolved body, or the
reason it is left out. A body with neither is not listed. As the reader's first reading, a label
runs in the program without the bodies that have one (`Labels.asks`), and the labels and constants
of the published bodies are checked on the published program (`Labels.check`). -/
def resolveLabels (checked : CheckedProgram) (own : Resolved.DeclarationId → Bool)
    (names : PublicNames) (inherited : Array NamedEntries) :
    CommandElabM (Std.HashMap String (Except String SourceSemantics.BodyDefinition)) := do
  let program := SourceSemantics.Program.ofChecked checked
  let dataName : Std.HashMap Name String :=
    (inherited.toList.flatMap (·.ids.toList) ++ names.declarations.toList).foldl
      (fun m (name, kind, id) => if kind == .data then m.insert (idPlaceholder id) name else m) {}
  let first : SourceSemantics.Program := { program with
    functions := program.functions.filter (!Labels.asks ·.body)
    methods := program.methods.filter (!Labels.asks ·.body) }
  let context : Labels.Context := {
    run := SourceSemantics.Dynamic.comptimeProgram first
    dataTypes := program.signatures.dataTypes
    dataName := fun id => dataName[idPlaceholder id]? }
  let functionName : Std.HashMap Name String := names.declarations.foldl
    (fun m (name, kind, id) => if kind == .function then m.insert (idPlaceholder id) name else m) {}
  let ordinal (body : SourceSemantics.BodyDefinition) : SourceInference.StatementId → Option Nat :=
    match preorder body with
    | .ok (nodes, _) =>
        let statements := nodes.toList.filterMap fun
          | .statement { id, form := .matchWith _, .. } => some id
          | _ => none
        fun id => statements.idxOf? id
    | .error _ => fun _ => none
  let mut results : Std.HashMap String (Except String SourceSemantics.BodyDefinition) := {}
  let mut resolved : Array (String × SourceSemantics.BodyDefinition × Labels.Uses) := #[]
  let bodies := (program.functions.filter (own ·.body.owner)).filterMap (fun fn =>
      (functionName[idPlaceholder fn.body.owner]?).map (·, fn.body)) ++
    (program.methods.filter (own ·.id.implementation)).filterMap fun m =>
      (names.methods.find? (·.2 == m.id)).map (·.1, m.body)
  for (name, body) in bodies do
    unless Labels.asks body do continue
    match Labels.resolveBody context body (ordinal body) with
    | .ok (body, uses) =>
        results := results.insert name (.ok body)
        resolved := resolved.push (name, body, uses)
    | .error (.leftOut reason) => results := results.insert name (.error reason)
    | .error (.bad message) => throwError "{name}: {message}"
  let replace (owner : String) (body : SourceSemantics.BodyDefinition) : Option SourceSemantics.BodyDefinition :=
    match results[owner]? with
    | some (.ok body) => some body
    | some (.error _) => none
    | none => some body
  let loaded : SourceSemantics.Program := { program with
    functions := program.functions.filterMap fun fn =>
      match functionName[idPlaceholder fn.body.owner]? with
      | some name => (replace name fn.body).map ({ fn with body := · })
      | none => some fn
    methods := program.methods.filterMap fun m =>
      match names.methods.find? (·.2 == m.id) with
      | some (name, _) => (replace name m.body).map ({ m with body := · })
      | none => some m }
  let loadedRun := SourceSemantics.Dynamic.comptimeProgram loaded
  for (name, body, uses) in resolved do
    if let some reason := Labels.check loaded loadedRun body uses then
      throwError "{name}: {reason}"
  return results

/-- Publish a checked source library under `id`, on `base`. The library is every declaration of
`checked` that `base` and the libraries under it do not hold. Names are the compiler's
(`NativeNames.publicNames`, with `generated` for impls the checked program does not name by a
head). The library is named `library`; its hash is the SHA-256 of each of `files`' paths and
digests and of `base`'s identity, so two publications share an identity only when they checked
the same bytes over the same library. A published body's origin is its declaration's file among
`files` (a derived impl's method: its data type, as the writer gives it); a body left out has
none. A generated body's origin is the writer's, as `generatedOrigins` gives it by declaration (an
impl's: of its methods). `contracts` is the library's available contract metadata. `leftOut` lists
omitted layouts and bodies. Their declarations keep their identities and signatures. The
invocation dictionaries the bodies select are supplied, the library is scoped by its own
modules where it can be (`withOwnModules`), and the fault catalog is certified. -/
def publishSource (id : Ident) (checked : CheckedProgram) (base : Loaded)
    (library : String) (module : Workspace.ModuleId) (files : List Workspace.RawSourceFile)
    (generated : List NativeNames.Generated := []) (leftOut : Array LeftOut := #[])
    (contracts : Array ContractInfo := #[])
    (generatedOrigins : List (Resolved.DeclarationId × Contracts.GeneratedOrigin) := [])
    (directory : Option System.FilePath := none) : CommandElabM Unit := do
  let inherited ← Load.prefixEntries (some base)
  let imported : Std.HashSet Name := inherited.foldl (init := {}) fun s lib =>
    lib.ids.foldl (fun s (_, _, i) => s.insert (idPlaceholder i)) s
  let own := fun (i : Resolved.DeclarationId) => !imported.contains (idPlaceholder i)
  -- A generated impl is named here once the checked program holds its signature.
  let generated := (generated ++ derivedNames checked own).filter fun g =>
    checked.signatures.implementations.any (·.id == g.id)
  let names ← ofExcept (NativeNames.publicNames checked.signatures own generated)
  -- Each file is hashed once.
  let hashed := files.map fun file =>
    (file.path, StandardSources.hex (StandardSources.sha256 file.content.toUTF8))
  -- The library's hash pins what was checked: each file's path and digest, in path order, and
  -- the library it was checked over.
  let pinned := (hashed.toArray.qsort (·.1 < ·.1)).toList.map fun (path, hash) => s!"{path}\n{hash}\n"
  let base' := base.library.identity
  let identity : LibraryIdentity := ⟨library, StandardSources.hex (StandardSources.sha256
    (String.join (s!"solcore-source/1\n{library}\n{base'.name}\n{base'.hash}\n" :: pinned)).toUTF8)⟩
  -- A derived impl's methods have the writer's origin: their data type, and the kind.
  let derivedOwner := fun (impl : Resolved.DeclarationId) =>
    (generated.find? (·.id == impl)).bind fun g => if g.path.getLast? == some "impl#Generic"
      then g.path.head? else none
  let origin := fun (declaration : Resolved.DeclarationId) (span : Syntax.SourceSpan) (name : String) =>
    hashed.find? (·.1 == span.source.path) |>.map fun (path, hash) =>
      let modulePath := ".".intercalate (declaration.moduleId.path.segments.map (·.text))
      match generatedOrigins.lookup declaration with
      | some g => ({ path, hash, item := g.item, generated := some g.kind, statementEnds := #[] } : BodyOrigin)
      | none => ({ path, hash, item := itemName [modulePath] name
                   generated := none, statementEnds := #[] } : BodyOrigin)
  let resolved ← resolveLabels checked own names inherited
  let leftOutName := fun (name : String) =>
    leftOut.any (fun o => o.what == "body" && o.name == name) ||
      match resolved[name]? with
      | some (.error _) => true
      | _ => false
  let mut origins := {}
  for (name, kind, declaration) in names.declarations do
    if leftOutName name then continue
    unless kind == .function do continue
    let some f := checked.signatures.functions.find? (·.id == declaration) | continue
    if let some o := origin declaration f.source.span name then origins := origins.insert name o
  for impl in checked.signatures.implementations.filter (own ·.id) do
    for m in impl.methods do
      let some (name, _) := names.methods.find? (·.2 == m.id) | continue
      if leftOutName name then continue
      let some o := origin impl.id m.source.span name | continue
      origins := origins.insert name <| match derivedOwner impl.id with
        | some owner => { o with item := owner, generated := some "DerivedGeneric" }
        | none => o
  let info : FragmentInfo := { identity, dependency := some base.library.identity, module, names,
                               contracts, origins, leftOut }
  let resolve := fun (name : String) (body : SourceSemantics.BodyDefinition) =>
    (.ok (resolved[name]?.getD (.ok body)) : Except String (Except String SourceSemantics.BodyDefinition))
  Load.publishChecked id info checked (some base) directory (resolve := resolve)
    fun fragment inherited =>
      withOwnModules (extendFragment fragment (inherited.toList.flatMap (·.ids.toList)))
        (inherited.toList.flatMap fun lib => lib.ids.toList.map (·.2.2.moduleId))

/-- Publish the std that `SolcoreSource.Checked` checked (`StandardWorkspace.checkedStandard?`) as
`id` over the source prelude `base`, without checking it again. Origins hash the bytes that check
read (`Standard.sources` of the imported std). -/
def publishCheckedStandard (id : Ident) (base : Loaded) (directory : Option System.FilePath := none) :
    CommandElabM Unit := do
  let env ← getEnv
  let (some checked, some standard) :=
      (StandardWorkspace.checkedStandard? env, StandardWorkspace.importedStandard? env)
    | throwError "import one checked full-source std (SolcoreSource.Checked)"
  let some module := (checked.signatures.functions.find? fun f =>
      f.id.moduleId.library == .standard && f.id.moduleId.path.render == "std").map (·.id.moduleId)
    | throwError "the checked std has no module std"
  publishSource id checked base "std" module standard.sources (directory := directory)

/-- Publish the project that `solcore_load_project_source` checked under `name` as `id` over the
published std `std`: the whole checked program (`StandardWorkspace.checkedProject?`) with its
checked contracts (`Contracts.ofChecked`), of which the library is what `std` and the libraries
under it do not hold. Origins hash the bytes the check read (`CheckedPart.sources`). -/
def publishCheckedProject (id : Ident) (name : Name) (std : Loaded)
    (directory : Option System.FilePath := none) : CommandElabM Unit := do
  let env ← getEnv
  let (some checked, some part) := (StandardWorkspace.checkedProject? env name,
      (StandardWorkspace.checkedProjects.getState env).find? name)
    | throwError "no checked source project {name} over one checked std"
  let some module := checked.environment.sourceEntry?
    | throwError "the checked project {name} has no entry module"
  let contracts ← ofExcept (Contracts.ofChecked checked part.modules part.contracts)
  publishSource id (contracts.extend checked) std "main" module part.sources
    (contracts := contracts.contracts.toArray) (generatedOrigins := contracts.generated)
    (leftOut := contracts.leftOut.toArray)
    (directory := directory)

/-- The natively published library named `name` (`preludeName` for the source prelude, `std` for
the checked std), if one is loaded. -/
def nativeLibrary? (name : String) : CommandElabM (Option Loaded) :=
  return (libraries.getState (← getEnv)).find? fun lib =>
    lib.sailCatalog.isNone && lib.library.name == name

/-- `solcore_publish_source_std L` publishes the std `SolcoreSource.Checked` checked under `L`, over
the source prelude (`solcore_load_source_prelude`). -/
elab "solcore_publish_source_std " id:ident : command => do
  let some base ← nativeLibrary? preludeName
    | throwErrorAt id "the source prelude is not loaded (solcore_load_source_prelude)"
  if (← nativeLibrary? "std").isSome then
    throwErrorAt id "a source std is already published"
  publishCheckedStandard id base

/-- `solcore_publish_project_source L` publishes the project `solcore_load_project_source L`
checked under `L`, over the published source std (`solcore_publish_source_std`). -/
elab "solcore_publish_project_source " id:ident : command => do
  let some std ← nativeLibrary? "std"
    | throwErrorAt id "no source std is published (solcore_publish_source_std)"
  publishCheckedProject id id.getId std

end Solcore.Prove.Load.SourcePrelude
