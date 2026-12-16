import Solcore.Prove.Load.Native
import Solcore.Prove.Load.SourcePrelude.Data
import Solcore.Prove.Load.NativeNames
import Solcore.Frontend.StandardSources
import Solcore.Frontend.StandardWorkspace.Command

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
them holds an identity of the libraries under it; otherwise keep its declarations' scope. -/
def withOwnModules (fragment : Fragment) (inherited : List Workspace.ModuleId) : Fragment :=
  let ids := fragment.names.declarations.toList.map (·.2.2)
  let modules := ids.foldl (fun ms (id : Resolved.DeclarationId) =>
    if ms.contains id.moduleId then ms else ms ++ [id.moduleId]) []
  if modules.any inherited.contains then fragment else
  let modules := modules.mergeSort fun a b => a.path.render ≤ b.path.render
  let stride := ids.foldl (fun n (id : Resolved.DeclarationId) => max n (id.declarationIndex + 1)) 1
  { fragment with scope := .modules modules stride }

/-- Publish a checked source library under `id`, on `base`. The library is every declaration of
`checked` that `base` and the libraries under it do not hold. Names are the compiler's
(`NativeNames.publicNames`, with `generated` for impls the checked program does not name by a
head). A body's origin is its declaration's file among `files`. `leftOut` lists the bodies the
producer did not check; their declarations keep their identities and signatures. The
invocation dictionaries the bodies select are supplied, the library is scoped by its own
modules where it can be (`withOwnModules`), and the fault catalog is certified. -/
def publishSource (id : Ident) (checked : CheckedProgram) (base : Loaded)
    (identity : LibraryIdentity) (module : Workspace.ModuleId) (files : List Workspace.RawSourceFile)
    (generated : List NativeNames.Generated := []) (leftOut : Array LeftOut := #[])
    (directory : Option System.FilePath := none) : CommandElabM Unit := do
  let inherited ← Load.prefixEntries (some base)
  let imported : Std.HashSet Name := inherited.foldl (init := {}) fun s lib =>
    lib.ids.foldl (fun s (_, _, i) => s.insert (idPlaceholder i)) s
  let own := fun (i : Resolved.DeclarationId) => !imported.contains (idPlaceholder i)
  -- A generated impl is named here once the checked program holds its signature.
  let generated := generated.filter fun g => checked.signatures.implementations.any (·.id == g.id)
  let names ← ofExcept (NativeNames.publicNames checked.signatures own generated)
  -- Each file is hashed once.
  let hashed := files.map fun file =>
    (file.path, StandardSources.hex (StandardSources.sha256 file.content.toUTF8))
  let origin := fun (declaration : Resolved.DeclarationId) (span : Syntax.SourceSpan) (name : String) =>
    hashed.find? (·.1 == span.source.path) |>.map fun (path, hash) =>
      let modulePath := ".".intercalate (declaration.moduleId.path.segments.map (·.text))
      ({ path, hash, item := itemName [modulePath] name
         generated := none, statementEnds := #[] } : BodyOrigin)
  let mut origins := {}
  for (name, kind, declaration) in names.declarations do
    unless kind == .function do continue
    let some f := checked.signatures.functions.find? (·.id == declaration) | continue
    if let some o := origin declaration f.source.span name then origins := origins.insert name o
  for impl in checked.signatures.implementations.filter (own ·.id) do
    for m in impl.methods do
      let some (name, _) := names.methods.find? (·.2 == m.id) | continue
      if let some o := origin impl.id m.source.span name then origins := origins.insert name o
  let info : FragmentInfo := { identity, dependency := some base.library.identity, module, names,
                               origins, leftOut }
  Load.publishChecked id info checked (some base) directory fun fragment inherited =>
    withOwnModules (extendFragment fragment (inherited.toList.flatMap (·.ids.toList)))
      (inherited.toList.flatMap fun lib => lib.ids.toList.map (·.2.2.moduleId))

/-- Publish the std that `SolcoreSource.Checked` checked (`StandardWorkspace.checkedStandard?`) as
`id` over the source prelude `base`, without checking it again. `files` are the sources that check
read, from the same root (`StandardWorkspace.readStandard`). -/
def publishCheckedStandard (id : Ident) (base : Loaded) (files : List Workspace.RawSourceFile)
    (directory : Option System.FilePath := none) : CommandElabM Unit := do
  let some checked := StandardWorkspace.checkedStandard? (← getEnv)
    | throwError "import one checked full-source std (SolcoreSource.Checked)"
  let some module := (checked.signatures.functions.find? fun f =>
      f.id.moduleId.library == .standard && f.id.moduleId.path.render == "std").map (·.id.moduleId)
    | throwError "the checked std has no module std"
  publishSource id checked base ⟨"std", "native"⟩ module files (directory := directory)

/-- Publish the project that `solcore_load_project_source` checked under `name` as `id` over the
published std `std`: the whole checked program (`StandardWorkspace.checkedProject?`), of which
the library is what `std` and the libraries under it do not hold. `files` are the project's
sources, from the root the check read (`StandardWorkspace.readProject`). -/
def publishCheckedProject (id : Ident) (name : Name) (std : Loaded)
    (files : List Workspace.RawSourceFile) (directory : Option System.FilePath := none) :
    CommandElabM Unit := do
  let some checked := StandardWorkspace.checkedProject? (← getEnv) name
    | throwError "no checked source project {name} over one checked std"
  let some module := checked.environment.sourceEntry?
    | throwError "the checked project {name} has no entry module"
  publishSource id checked std ⟨"main", "native"⟩ module files (directory := directory)

end Solcore.Prove.Load.SourcePrelude
