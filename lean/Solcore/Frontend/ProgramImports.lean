import Solcore.Frontend.ProgramInterfaces

/-!
# Program imports

Import visibility over explicit public interfaces. Main declarations: `ProgramImports`,
`buildProgramImports`, `ProgramImportError`.
-/

/-!
Import visibility over explicit whole-program public interfaces.

The target module is resolved canonically, while item imports read only its
fixed-point public interface.  Value imports preserve overload sets; operator
selectors use their spelling as a value-namespace name.
-/

set_option autoImplicit false

namespace Solcore.Frontend

/-- One imported namespace spelling and the module it denotes. A plain import of a nested path
binds its last component and, as upstream binds both, the full path it is seen by (`path`). -/
structure ProgramImportedNamespace where
  localName : String
  target : Workspace.ModuleId
  /-- The full path, for a plain import of two or more components seen; otherwise empty. -/
  path : List String := []
  deriving Repr, DecidableEq

/-- One unqualified imported type spelling. -/
structure ProgramImportedType where
  localName : String
  declaration : ProgramDeclaration
  constructors : ProgramConstructorVisibility := .notData
  deriving Repr

/-- One unqualified imported trait spelling. -/
structure ProgramImportedTrait where
  localName : String
  declaration : ProgramDeclaration
  deriving Repr

/-- One unqualified imported value spelling.  Several rows may form an
overload set under the same local name. -/
structure ProgramImportedValue where
  localName : String
  declaration : ProgramDeclaration
  deriving Repr

/-- One unqualified spelling that an import of upstream's `std.opcodes` binds to one of its
functions (`standardOpcodeNames`), or that an import of `std` binds to its `panic`
(`standardPanicBindings`). -/
structure ProgramImportedBuiltin where
  localName : String
  function : String
  deriving Repr, DecidableEq

/-- Direct visibility contributed by all imports in one source module. -/
structure ProgramImports where
  hasImports : Bool := false
  publicInterfaces : ProgramInterfaces := { entries := [] }
  namespaces : List ProgramImportedNamespace := []
  types : List ProgramImportedType := []
  traits : List ProgramImportedTrait := []
  values : List ProgramImportedValue := []
  builtins : List ProgramImportedBuiltin := []
  /-- Only synthetic identifiers in compiler-generated syntax consult this catalog. -/
  generated : List ProgramDeclaration := []
  /-- The namespace paths that stand for upstream's `std.opcodes`: `opcodes` and `std.opcodes` for
  a plain import, the alias for a namespace import. -/
  builtinNamespaces : List (List String) := []
  /-- The `std.opcodes` functions and std's `panic` that a plain or namespace import of a user
  module names qualified, the module re-exporting them, and std's `panic` that a plain or
  namespace import of `std` names (`standardPanicQualified`): each namespace path, public name
  and function. -/
  builtinQualified : List (List String × String × String) := []
  deriving Repr

/-- Import construction failures which cannot be interpreted as name absence. -/
inductive ProgramImportError where
  | unknownModule
      (importer : Workspace.ModuleId)
      (external : Bool)
      (components : List String)
  | ambiguousModule
      (importer : Workspace.ModuleId)
      (external : Bool)
      (components : List String)
      (candidates : List Workspace.ModuleId)
  | unknownSelectedType
      (importer target : Workspace.ModuleId)
      (name : String)
  | ambiguousSelectedType
      (importer target : Workspace.ModuleId)
      (name : String)
      (candidates : List Resolved.DeclarationId)
  | ambiguousSelectedTrait
      (importer target : Workspace.ModuleId)
      (name : String)
      (candidates : List Resolved.DeclarationId)
  | publicInterface (errors : List ProgramInterfaceError)
  deriving Repr, DecidableEq

/-- Spelling components of one parsed import module path. -/
def programImportModuleComponents (path : Syntax.ModulePath) : List String :=
  programModulePathComponents path

/-- Resolve a direct import path against canonical program modules. -/
def resolveProgramImportModule
    (environment : ProgramEnvironment) (importer : Workspace.ModuleId)
    (path : Syntax.ModulePath) : Except ProgramImportError Workspace.ModuleId :=
  let components := programImportModuleComponents path
  let external := path.value.externalMarker.isSome
  match resolveProgramModulePath? environment importer path with
  | none => .error (.unknownModule importer external components)
  | some target => .ok target

private def selectorSpelling (selector : Syntax.SelectorName) : String :=
  match selector.value with
  | .identifier name => name.value
  | .operator spelling => spelling

private def hiddenSelectorNames
    (clause : Option Syntax.HidingClause) : List String :=
  match clause with
  | none => []
  | some clause => clause.value.names.toList.map selectorSpelling

private def isHidden (hidden : List String) (source localName : String) : Bool :=
  hidden.contains source || hidden.contains localName

private def targetEntities
    (interfaces : ProgramInterfaces) (target : Workspace.ModuleId)
    (nameSpace : ProgramDeclarationNamespace) : List ProgramPublicEntity :=
  match interfaces.interface? target with
  | none => []
  | some interface => interface.entities.filter fun entity =>
      entity.declaration.nameSpace == some nameSpace

private def wildcardTypes
    (interfaces : ProgramInterfaces) (target : Workspace.ModuleId)
    (hidden : List String) : List ProgramImportedType :=
  (targetEntities interfaces target .type).filterMap fun entity =>
    if hidden.contains entity.publicName then none
    else some {
      localName := entity.publicName
      declaration := entity.declaration
      constructors := entity.constructors
    }

private def wildcardTraits
    (interfaces : ProgramInterfaces) (target : Workspace.ModuleId)
    (hidden : List String) : List ProgramImportedTrait :=
  (targetEntities interfaces target .trait).filterMap fun entity =>
    if hidden.contains entity.publicName then none
    else some {
      localName := entity.publicName
      declaration := entity.declaration
    }

private def wildcardValues
    (interfaces : ProgramInterfaces) (target : Workspace.ModuleId)
    (hidden : List String) : List ProgramImportedValue :=
  (targetEntities interfaces target .value).filterMap fun entity =>
    if hidden.contains entity.publicName then none
    else some {
      localName := entity.publicName
      declaration := entity.declaration
    }

/-- The std names a user module's interface carries (`ProgramPublicStandard`). -/
private def targetStandard (interfaces : ProgramInterfaces) (target : Workspace.ModuleId) :
    List ProgramPublicStandard :=
  ((interfaces.interface? target).map (·.standard)).getD []

/-- Whether a std name is one of Lean's builtins: one of `std.opcodes`' functions, or std's
`panic`. -/
private def standardBuiltinOrigin (entry : ProgramPublicStandard) : Bool :=
  entry.originModule == ["std", "opcodes"] ||
    (entry.originModule == ["std"] && entry.originName == "panic")

/-- The builtins that std names a user module re-exports give under a local name: each of
`std.opcodes`' functions and std's `panic` its function, which `builtinNamed?` reads as it reads a
direct import's. Another std name binds nothing, as an import of its std module binds nothing. -/
private def relayedBuiltins (localName : String) (entries : List ProgramPublicStandard) :
    List ProgramImportedBuiltin :=
  entries.filterMap fun entry =>
    if standardBuiltinOrigin entry then
      some { localName, function := entry.originName }
    else none

private structure SelectedDeclarations where
  errors : List ProgramImportError := []
  types : List ProgramImportedType := []
  traits : List ProgramImportedTrait := []
  values : List ProgramImportedValue := []
  builtins : List ProgramImportedBuiltin := []

private def selectedTrait
    (importer target : Workspace.ModuleId) (sourceName localName : String) :
    List ProgramDeclaration →
      List ProgramImportError × List ProgramImportedTrait
  | [] => ([], [])
  | [declaration] => ([], [{ localName, declaration }])
  | declarations =>
      ([.ambiguousSelectedTrait importer target sourceName
        (declarations.map (·.id))], [])

private def selectedDeclarations
    (interfaces : ProgramInterfaces) (importer target : Workspace.ModuleId)
    (hidden : List String) (selection : Syntax.SelectedImport) :
    SelectedDeclarations :=
  let sourceName := selectorSpelling selection.value.source
  let localName := selection.value.alias.map (·.value) |>.getD sourceName
  if isHidden hidden sourceName localName then
    {}
  else
    let typeCandidates := (targetEntities interfaces target .type).filter fun entity =>
      entity.publicName == sourceName
    let traitCandidates := interfaces.entitiesNamed target .trait sourceName
    let valueCandidates := interfaces.entitiesNamed target .value sourceName
    let typeResult : List ProgramImportError × List ProgramImportedType :=
      match typeCandidates with
      | [] => ([], [])
      | [entity] => ([], [{
          localName
          declaration := entity.declaration
          constructors := entity.constructors
        }])
      | entities =>
          ([.ambiguousSelectedType importer target sourceName
            (entities.map (·.declaration.id))], [])
    let traitResult := selectedTrait importer target sourceName localName
      traitCandidates
    let values := valueCandidates.map fun declaration =>
      { localName, declaration : ProgramImportedValue }
    let standard := (targetStandard interfaces target).filter (·.publicName == sourceName)
    let absent := typeCandidates.isEmpty && traitCandidates.isEmpty &&
      valueCandidates.isEmpty && standard.isEmpty
    {
      errors :=
        (if absent then [.unknownSelectedType importer target sourceName]
          else []) ++ typeResult.1 ++ traitResult.1
      types := typeResult.2
      traits := traitResult.2
      values
      builtins := relayedBuiltins localName standard
    }

private def selectedDeclarationsList
    (interfaces : ProgramInterfaces) (importer target : Workspace.ModuleId)
    (hidden : List String) (selections : List Syntax.SelectedImport) :
    SelectedDeclarations :=
  selections.foldl (fun result selection =>
    let next := selectedDeclarations interfaces importer target hidden selection
    {
      errors := result.errors ++ next.errors
      types := result.types ++ next.types
      traits := result.traits ++ next.traits
      values := result.values ++ next.values
      builtins := result.builtins ++ next.builtins
    }) {}

private def defaultNamespaceName (path : Syntax.ModulePath) : String :=
  (programImportModuleComponents path).getLast!

/-- The full path a plain import binds: the components it is seen by, a leading `lib` and an
external library's name dropped where more follow, as upstream's `visible_module_segments`; empty
where one component is seen, as the last component is that path. -/
private def seenNamespacePath (path : Syntax.ModulePath) : List String :=
  let components := programImportModuleComponents path
  let seen :=
    if components.length > 1 &&
        (path.value.externalMarker.isSome || components.head? == some "lib") then
      components.drop 1
    else components
  if seen.length > 1 then seen else []

private def addNamespace
    (visibility : ProgramImports) (localName : String)
    (target : Workspace.ModuleId) (path : List String := []) : ProgramImports := {
  visibility with
  namespaces := visibility.namespaces ++ [{ localName, target, path }]
}

private def importedTypeKeyEq
    (left right : ProgramImportedType) : Bool :=
  left.localName == right.localName &&
    decide (left.declaration.id = right.declaration.id)

private def appendImportedType :
    List ProgramImportedType → ProgramImportedType → List ProgramImportedType
  | [], imported => [imported]
  | previous :: rest, imported =>
      if importedTypeKeyEq previous imported then
        { previous with
          constructors := previous.constructors.merge previous.declaration
            imported.constructors } :: rest
      else
        previous :: appendImportedType rest imported

private def mergeImportedTypes
    (left right : List ProgramImportedType) : List ProgramImportedType :=
  right.foldl appendImportedType left

private def addWildcardDeclarations
    (visibility : ProgramImports)
    (types : List ProgramImportedType)
    (traits : List ProgramImportedTrait)
    (values : List ProgramImportedValue) : ProgramImports := {
  visibility with
  types := mergeImportedTypes visibility.types types
  traits := visibility.traits ++ traits
  values := visibility.values ++ values
}

/-- A local name an earlier import declaration bound, with its import group
(`ProgramDeclarationNamespace.importGroup`) and the module it came from. -/
private structure EarlierBinding where
  localName : String
  group : ProgramDeclarationNamespace
  target : Workspace.ModuleId

/-- Whether an earlier import declaration bound this local name in the declaration's group from
the same module. Upstream keeps that first binding and ignores the later one; the same name from
another module is upstream's `SC0120`, which stays an ambiguity here. -/
private def boundEarlier (earlier : List EarlierBinding) (target : Workspace.ModuleId)
    (localName : String) (declaration : ProgramDeclaration) : Bool :=
  match declaration.nameSpace with
  | none => false
  | some nameSpace => earlier.any fun binding =>
      binding.localName == localName && binding.group == nameSpace.importGroup &&
        decide (binding.target = target)

private def bindingOf (target : Workspace.ModuleId) (localName : String)
    (declaration : ProgramDeclaration) : Option EarlierBinding :=
  declaration.nameSpace.map fun nameSpace =>
    { localName, group := nameSpace.importGroup, target }

/-- One import declaration's rows, less those an earlier declaration bound from the same
module, and the bindings all of its rows make. -/
private def keepFirstBindings (earlier : List EarlierBinding) (target : Workspace.ModuleId)
    (types : List ProgramImportedType) (traits : List ProgramImportedTrait)
    (values : List ProgramImportedValue) :
    (List ProgramImportedType × List ProgramImportedTrait × List ProgramImportedValue) ×
      List EarlierBinding :=
  ((types.filter fun row => !boundEarlier earlier target row.localName row.declaration,
    traits.filter fun row => !boundEarlier earlier target row.localName row.declaration,
    values.filter fun row => !boundEarlier earlier target row.localName row.declaration),
   types.filterMap (fun row => bindingOf target row.localName row.declaration) ++
     traits.filterMap (fun row => bindingOf target row.localName row.declaration) ++
     values.filterMap (fun row => bindingOf target row.localName row.declaration))

/-- An import of upstream's `std.opcodes`: the functions it binds, less the names an earlier import
of it bound, as upstream keeps the first, and the namespace paths that stand for the module, by
which its functions are named qualified: `opcodes` and `std.opcodes` for a plain import, and the
alias for a namespace import. -/
private def processStandardOpcodesImport (earlier : List EarlierBinding)
    (visibility : ProgramImports) (declaration : Syntax.ImportDecl) :
    ProgramImports × List EarlierBinding :=
  let bindings := (standardOpcodeBindings declaration).filter fun (localName, _) =>
    !earlier.any fun binding => binding.localName == localName &&
      binding.group == .value && decide (binding.target = standardOpcodesModule)
  let namespaces : List (List String) := match declaration.value with
    | .plain path =>
        let components := programModulePathComponents path
        (components.getLast?.toList.map ([·])) ++ [components]
    | .namespace _ alias => [[alias.value]]
    | _ => []
  ({ visibility with
      builtins := visibility.builtins ++ bindings.map fun (localName, function) =>
        { localName, function }
      builtinNamespaces := visibility.builtinNamespaces ++ namespaces },
    bindings.map fun (localName, _) =>
      { localName, group := .value, target := standardOpcodesModule })

/-- A plain or namespace import of a user module names qualified, under the import's namespace
path, the `std.opcodes` functions and std's `panic` the module re-exports. -/
private def addRelayedQualified (interfaces : ProgramInterfaces) (target : Workspace.ModuleId)
    (namespacePath : List String) (visibility : ProgramImports) : ProgramImports :=
  { visibility with
    builtinQualified := visibility.builtinQualified ++
      ((targetStandard interfaces target).filter standardBuiltinOrigin).map
        fun entry => (namespacePath, entry.publicName, entry.originName) }

private def processImport
    (environment : ProgramEnvironment) (interfaces : ProgramInterfaces)
    (importer : Workspace.ModuleId) (earlier : List EarlierBinding)
    (visibility : ProgramImports) (declaration : Syntax.ImportDecl) :
    List ProgramImportError × ProgramImports × List EarlierBinding :=
  if isStandardOpcodesImport environment importer declaration then
    let (visibility, bindings) := processStandardOpcodesImport earlier visibility declaration
    ([], visibility, bindings)
  else if (standardModuleImportExports? environment importer declaration).isSome then
    -- One of upstream's other std modules: Lean has none of its declarations, so its names bind
    -- nothing and resolve as they would without the import, but for std's `panic`, which is
    -- Lean's builtin. The load checks the import (`standardModuleImportErrors`).
    ([], { visibility with
        builtins := visibility.builtins ++
          (standardPanicBindings environment importer declaration).map fun (localName, function) =>
            { localName, function }
        builtinQualified := visibility.builtinQualified ++
          standardPanicQualified environment importer declaration }, [])
  else
  match declaration.value with
  | .plain path =>
      match resolveProgramImportModule environment importer path with
      | .error error => ([error], visibility, [])
      | .ok target =>
          let seen := seenNamespacePath path
          let visibility := addRelayedQualified interfaces target [defaultNamespaceName path]
            (addNamespace visibility (defaultNamespaceName path) target seen)
          ([], if seen.isEmpty then visibility
            else addRelayedQualified interfaces target seen visibility, [])
  | .namespace path alias =>
      match resolveProgramImportModule environment importer path with
      | .error error => ([error], visibility, [])
      | .ok target =>
          ([], addRelayedQualified interfaces target [alias.value]
            (addNamespace visibility alias.value target), [])
  | .wildcard path hidingClause =>
      match resolveProgramImportModule environment importer path with
      | .error error => ([error], visibility, [])
      | .ok target =>
          let hidden := hiddenSelectorNames hidingClause
          let ((types, traits, values), bindings) := keepFirstBindings earlier target
            (wildcardTypes interfaces target hidden)
            (wildcardTraits interfaces target hidden)
            (wildcardValues interfaces target hidden)
          let relayed := ((targetStandard interfaces target).filter fun entry =>
            !hidden.contains entry.publicName).flatMap fun entry =>
              relayedBuiltins entry.publicName [entry]
          let visibility := addWildcardDeclarations visibility types traits values
          ([], { visibility with builtins := visibility.builtins ++ relayed }, bindings)
  | .selected selection path hidingClause =>
      match resolveProgramImportModule environment importer path with
      | .error error => ([error], visibility, [])
      | .ok target =>
          let selected := selectedDeclarationsList interfaces importer target
            (hiddenSelectorNames hidingClause) selection.elements.toList
          let ((types, traits, values), bindings) := keepFirstBindings earlier target
            selected.types selected.traits selected.values
          let visibility := addWildcardDeclarations visibility types traits values
          (selected.errors,
            { visibility with builtins := visibility.builtins ++ selected.builtins }, bindings)

private def importsInModule (module : ProgramModule) : List Syntax.ImportDecl :=
  module.source.items.filterMap fun item =>
    match item.value with
    | .importDecl declaration => some declaration
    | _ => none

/-- The module path of one import declaration, whatever its form. -/
private def importDeclarationPath (declaration : Syntax.ImportDecl) : Syntax.ModulePath :=
  match declaration.value with
  | .plain path => path
  | .namespace path _ => path
  | .wildcard path _ => path
  | .selected _ path _ => path

/-- The program modules that a module's imports name, whatever the import's form, in import
order. An import of an unknown module or of one of upstream's std modules names none. These are
the modules whose scope upstream's lookup of an operator's trait method searches after the
module's own (`lookup_imported_operator_class_method`). -/
def ProgramEnvironment.importedModules (environment : ProgramEnvironment)
    (importer : Workspace.ModuleId) : List Workspace.ModuleId :=
  match environment.modules.find? fun module => decide (module.id = importer) with
  | none => []
  | some module => (importsInModule module).filterMap fun declaration =>
      resolveProgramModulePath? environment importer (importDeclarationPath declaration)

private def buildProgramImportsFrom
    (environment : ProgramEnvironment) (interfaces : ProgramInterfaces)
    (importer : Workspace.ModuleId)
    (declarations : List Syntax.ImportDecl) :
    List ProgramImportError × ProgramImports :=
  let result := declarations.foldl
      (fun (result : List ProgramImportError × ProgramImports × List EarlierBinding)
        declaration =>
    let (errors, visibility, earlier) := result
    let (next, nextVisibility, bindings) :=
      processImport environment interfaces importer earlier visibility declaration
    (errors ++ next, nextVisibility, earlier ++ bindings))
    ([], {
      hasImports := !declarations.isEmpty
      publicInterfaces := interfaces
    }, [])
  (result.1, result.2.1)

/-- Prelude traits enter an otherwise unbound trait name, after ordinary scoped imports.
Their declarations live beside the native sum and retain their defining identities. -/
private def withPreludeTraits (environment : ProgramEnvironment) (imports : ProgramImports) :
    ProgramImports := Id.run do
  if environment.profile != .fullSource then return imports
  let mut traits := imports.traits
  for name in ["invokable", "Str"] do
    unless traits.any (·.localName == name) do
      if let some decl := (environment.traitsNamed name).find? (isBuiltinSumModule ·.id.moduleId) then
        traits := traits ++ [⟨name, decl⟩]
  return {imports with traits, generated := environment.declarations}

/-- Build public-interface-backed visibility for one program module, refused for the interface
errors of the modules it reaches (`buildProgramInterfacesFrom`). Scopes not owned by the
environment retain the old empty-import behavior. -/
def buildProgramImports
    (environment : ProgramEnvironment) (importer : Workspace.ModuleId) :
    Except (List ProgramImportError) ProgramImports :=
  match environment.modules.find? fun module => decide (module.id = importer) with
  | none => .ok {}
  | some module =>
      match buildProgramInterfacesFrom environment importer with
      | .error errors => .error [.publicInterface errors]
      | .ok interfaces =>
          let result := buildProgramImportsFrom environment interfaces importer
            (importsInModule module)
          if result.1.isEmpty then .ok (withPreludeTraits environment result.2) else .error result.1

/-- Each module's import visibility, as `buildProgramImports` gives it: built once for a program
check (`ImportTable.build`) instead of at each name lookup. -/
structure ImportTable where
  entries : List (Workspace.ModuleId × Except (List ProgramImportError) ProgramImports) := []

namespace ImportTable

/-- One entry for each of the environment's modules. -/
def build (environment : ProgramEnvironment) : ImportTable :=
  ⟨environment.modules.map fun module => (module.id, buildProgramImports environment module.id)⟩

/-- Every entry is what `buildProgramImports` gives for its module. -/
def Sound (environment : ProgramEnvironment) (table : ImportTable) : Prop :=
  ∀ entry ∈ table.entries, entry.2 = buildProgramImports environment entry.1

theorem sound_empty {environment : ProgramEnvironment} : Sound environment {} := by
  intro entry member
  cases member

theorem sound_build (environment : ProgramEnvironment) : Sound environment (build environment) := by
  intro entry member
  rcases List.mem_map.mp member with ⟨module, _, rfl⟩
  rfl

/-- A module's import visibility: its entry, or else built. -/
def lookup (table : ImportTable) (environment : ProgramEnvironment)
    (module : Workspace.ModuleId) : Except (List ProgramImportError) ProgramImports :=
  match table.entries.find? fun entry => decide (entry.1 = module) with
  | some entry => entry.2
  | none => buildProgramImports environment module

/-- A sound table's lookup is the build. -/
theorem lookup_eq {environment : ProgramEnvironment} {table : ImportTable}
    (sound : Sound environment table) (module : Workspace.ModuleId) :
    table.lookup environment module = buildProgramImports environment module := by
  unfold lookup
  split
  · rename_i entry found
    have chosen : entry.1 = module := by simpa using List.find?_some found
    rw [sound entry (List.mem_of_find?_eq_some found), chosen]
  · rfl

end ImportTable

namespace ProgramImports

private def deduplicateDeclarationsAux
    (seen : List Resolved.DeclarationId) :
    List ProgramDeclaration → List ProgramDeclaration
  | [] => []
  | declaration :: rest =>
      if seen.any fun id => decide (id = declaration.id) then
        deduplicateDeclarationsAux seen rest
      else
        declaration :: deduplicateDeclarationsAux (declaration.id :: seen) rest

/-- Compiler-generated identifiers are single syntax tokens containing dots.
They never enter source imports, re-exports or receiver-method enumeration. -/
private def generatedNamed (visibility : ProgramImports) (space : ProgramDeclarationNamespace)
    (name : String) : List ProgramDeclaration :=
  visibility.generated.filter fun d =>
    d.id.moduleId.library == .standard && d.nameSpace == some space &&
      name == "$derive." ++ d.id.moduleId.path.render ++ "." ++ d.name.getD ""

/-- Imported type bindings, including constructor visibility, under one local
spelling.  Import construction has already merged repeated bindings of the
same declaration. -/
def typeBindingsNamed (visibility : ProgramImports) (name : String) :
    List ProgramImportedType :=
  if name.startsWith "$derive." then
    (visibility.generatedNamed .type name).map fun d => ⟨name, d, d.localConstructorVisibility⟩
  else visibility.types.filter fun imported => imported.localName == name

/-- Unqualified imported type candidates in declaration/import order. -/
def typesNamed (visibility : ProgramImports) (name : String) :
    List ProgramDeclaration :=
  deduplicateDeclarationsAux [] <|
    (visibility.typeBindingsNamed name).map (·.declaration)

/-- Unqualified imported trait candidates in declaration/import order. -/
def traitsNamed (visibility : ProgramImports) (name : String) :
    List ProgramDeclaration :=
  if name.startsWith "$derive." then visibility.generatedNamed .trait name else
  deduplicateDeclarationsAux [] <|
    visibility.traits.filterMap fun imported =>
      if imported.localName == name then some imported.declaration else none

/-- The `std.opcodes` functions an import binds the name to. -/
def builtinsNamed (visibility : ProgramImports) (name : String) : List String :=
  (visibility.builtins.filter (·.localName == name)).map (·.function)

/-- Unqualified imported value candidates in declaration/import order.
All distinct declarations in an imported overload set are retained. -/
def valuesNamed (visibility : ProgramImports) (name : String) :
    List ProgramDeclaration :=
  if name.startsWith "$derive." then visibility.generatedNamed .value name else
  deduplicateDeclarationsAux [] <|
    visibility.values.filterMap fun imported =>
      if imported.localName == name then some imported.declaration else none

/-- Modules denoted by an imported namespace spelling. -/
def modulesNamed (visibility : ProgramImports) (name : String) :
    List Workspace.ModuleId :=
  (visibility.namespaces.filterMap fun imported =>
    if imported.localName == name then some imported.target else none).eraseDups

/-- Whether the first component denotes an imported module namespace, or begins the full path of a
nested plain import. -/
def hasNamespaceRoot (visibility : ProgramImports) : List String → Bool
  | [] => false
  | root :: _ => !(visibility.modulesNamed root).isEmpty ||
      visibility.namespaces.any fun imported => imported.path.head? == some root

/-- The modules a path reaches from modules through their public module re-export bindings. -/
def followModulePath (visibility : ProgramImports) (targets : List Workspace.ModuleId)
    (path : List String) : List Workspace.ModuleId :=
  path.foldl (fun targets component =>
    (targets.flatMap fun target =>
      visibility.publicInterfaces.modulesNamed target component).eraseDups) targets

/-- Follow an imported namespace, by its spelling or by a nested plain import's full path, and then
any public module re-export bindings. -/
def namespacePathTargets (visibility : ProgramImports) :
    List String → List Workspace.ModuleId
  | [] => []
  | root :: rest =>
      (visibility.followModulePath (visibility.modulesNamed root) rest ++
        visibility.namespaces.flatMap fun imported =>
          if !imported.path.isEmpty && imported.path.isPrefixOf (root :: rest) then
            visibility.followModulePath [imported.target]
              ((root :: rest).drop imported.path.length)
          else []).eraseDups

/-- Public declarations reached through an imported/re-exported module path. -/
def declarationsInNamespacePathNamed
    (visibility : ProgramImports) (path : List String)
    (nameSpace : ProgramDeclarationNamespace) (name : String) :
    List ProgramDeclaration :=
  deduplicateDeclarationsAux [] <|
    (visibility.namespacePathTargets path).flatMap fun target =>
      visibility.publicInterfaces.entitiesNamed target nameSpace name

private def publicTypeEntityKeyEq
    (left right : ProgramPublicEntity) : Bool :=
  left.publicName == right.publicName &&
    decide (left.declaration.id = right.declaration.id)

private def appendPublicTypeEntity :
    List ProgramPublicEntity → ProgramPublicEntity → List ProgramPublicEntity
  | [], entity => [entity]
  | previous :: rest, entity =>
      if publicTypeEntityKeyEq previous entity then
        { previous with
          constructors := previous.constructors.merge previous.declaration
            entity.constructors } :: rest
      else
        previous :: appendPublicTypeEntity rest entity

/-- Public type bindings, with constructor visibility, reached through an
imported/re-exported namespace path. -/
def typeEntitiesInNamespacePathNamed
    (visibility : ProgramImports) (path : List String) (name : String) :
    List ProgramPublicEntity :=
  (visibility.namespacePathTargets path).foldl (fun entities target =>
    match visibility.publicInterfaces.interface? target with
    | none => entities
    | some interface =>
        (interface.entities.filter fun entity =>
          entity.publicName == name &&
            entity.declaration.nameSpace == some .type).foldl
              appendPublicTypeEntity entities) []

private def reachableNamespaceTargetsAux
    (interfaces : ProgramInterfaces) :
    Nat → List Workspace.ModuleId → List Workspace.ModuleId →
      List Workspace.ModuleId
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, target :: pending =>
      if seen.any fun previous => decide (previous = target) then
        reachableNamespaceTargetsAux interfaces fuel seen pending
      else
        let next := match interfaces.interface? target with
          | none => []
          | some interface => interface.modules.map (·.target)
        reachableNamespaceTargetsAux interfaces fuel (seen ++ [target])
          (pending ++ next)

private def reachableNamespaceTargets
    (visibility : ProgramImports) : List Workspace.ModuleId :=
  let publicEdges := visibility.publicInterfaces.entries.foldl
    (fun total entry => total + entry.2.modules.length) 0
  reachableNamespaceTargetsAux visibility.publicInterfaces
    (visibility.namespaces.length + publicEdges + 1) []
    (visibility.namespaces.map (·.target))

/-- The public traits of the modules an imported namespace reaches, through the module re-exports
it follows (`reachableNamespaceTargets`): the module sees each of them qualified, and upstream
gives each one's methods under that qualifier as candidates for a receiver's method call. -/
def namespaceTraitIds (visibility : ProgramImports) : List Resolved.DeclarationId :=
  visibility.reachableNamespaceTargets.flatMap fun target =>
    match visibility.publicInterfaces.interface? target with
    | none => []
    | some interface => interface.entities.filterMap fun entity =>
        if entity.declaration.nameSpace == some .trait then some entity.declaration.id else none

/-- Visibility by defining identity, including renamed and namespace imports. -/
def visibleStandardTrait? (visibility : ProgramImports) (environment : ProgramEnvironment)
    (owner : Workspace.ModuleId) (path name : String) : Option ProgramDeclaration := do
  let d ← environment.declarations.find? fun d =>
    d.kind == .trait && d.id.moduleId.library == .standard &&
      d.id.moduleId.path.render == path && d.name == some name
  guard (owner == d.id.moduleId || visibility.traits.any (·.declaration.id == d.id) ||
    visibility.namespaceTraitIds.contains d.id)
  return d

def standardGeneric? (visibility : ProgramImports) (environment : ProgramEnvironment)
    (owner : Workspace.ModuleId) : Option ProgramDeclaration :=
  visibility.visibleStandardTrait? environment owner "Generic" "Generic"

/-- The std traits that the modules an imported namespace reaches export, each by the std module
that declares it and its name there. -/
def namespaceStandardTraits (visibility : ProgramImports) : List (List String × String) :=
  visibility.reachableNamespaceTargets.flatMap fun target =>
    match visibility.publicInterfaces.interface? target with
    | none => []
    | some interface => interface.standard.filterMap fun entry =>
        if entry.nameSpace == .trait then some (entry.originModule, entry.originName) else none

/-- Constructor visibility available for a declaration through any direct
unqualified import or imported public namespace. -/
def constructorVisibilityForDeclaration?
    (visibility : ProgramImports) (id : Resolved.DeclarationId) :
    Option ProgramConstructorVisibility :=
  let direct := visibility.types.filterMap fun imported =>
    if decide (imported.declaration.id = id) then
      some (imported.declaration, imported.constructors)
    else none
  let qualified := visibility.reachableNamespaceTargets.flatMap fun target =>
    match visibility.publicInterfaces.interface? target with
    | none => []
    | some interface => interface.entities.filterMap fun entity =>
        if entity.declaration.nameSpace == some .type &&
            decide (entity.declaration.id = id) then
          some (entity.declaration, entity.constructors)
        else none
  match direct ++ qualified with
  | [] => none
  | first :: rest =>
      some <| rest.foldl (fun constructors candidate =>
        constructors.merge first.1 candidate.2) first.2

/-- Public types reached through an imported/re-exported module path. -/
def typesInNamespacePathNamed (visibility : ProgramImports)
    (path : List String) (name : String) : List ProgramDeclaration :=
  visibility.declarationsInNamespacePathNamed path .type name

/-- Public traits reached through an imported/re-exported module path. -/
def traitsInNamespacePathNamed (visibility : ProgramImports)
    (path : List String) (name : String) : List ProgramDeclaration :=
  visibility.declarationsInNamespacePathNamed path .trait name

/-- Public values reached through an imported/re-exported module path. -/
def valuesInNamespacePathNamed (visibility : ProgramImports)
    (path : List String) (name : String) : List ProgramDeclaration :=
  visibility.declarationsInNamespacePathNamed path .value name

end ProgramImports

end Solcore.Frontend
