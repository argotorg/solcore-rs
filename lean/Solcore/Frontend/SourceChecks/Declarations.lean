import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.SourceChecks.DataRecursion
import Solcore.Frontend.SourceChecks.GeneratedNames

/-! Checks of a declaration as written, before its signature is formed: the lists that bind
names in it and in its methods and members. -/
namespace Solcore.Frontend.SourceChecks
open Syntax

def checkTypeParameterList (names : List Identifier) : List Diagnostic :=
  checkNameList "type parameter list" names

def genericNames (parameters : Option GenericParameters) : List Identifier :=
  (parameters.map (·.elements.toList)).getD []

/-- A function's or method's type parameter list, then its parameter list. -/
def checkSignatureLists (signature : FunctionSignature) : List Diagnostic :=
  checkTypeParameterList (genericNames signature.genericParameters) ++
    checkParameterList signature.parameters

/-- The type parameter list of a type alias or of an enum or struct. -/
def checkTypeDeclarationLists : TopItemValue → List Diagnostic
  | .typeAlias a => checkTypeParameterList ((a.value.parameters.map (·.elements)).getD [])
  | .enum e => checkTypeParameterList (genericNames e.value.parameters)
  | _ => []

/-- A repeated member points back to its first declaration (`SC0108`), as upstream's scope builder
and `check_member_names` report it; `scope` is the compiler's name for the namespace. -/
def checkMemberNames (scope : String) (names : List (String × SourceSpan)) :
    List Diagnostic := Id.run do
  let mut seen : List (String × SourceSpan) := []
  let mut errors := []
  for (name, span) in names do
    if let some (_, first) := seen.find? (·.1 == name) then
      errors := ⟨"SC0108", span, s!"duplicate declaration '{name}' in {scope} namespace",
        first, []⟩ :: errors
    else seen := (name, span) :: seen
  return errors.reverse

def memberEntry (name : Identifier) : String × SourceSpan := (name.value, name.span)

/-- An enum's or struct's constructors under their qualified names, `Type.Constructor`. -/
def constructorEntries (e : EnumDecl) : List (String × SourceSpan) :=
  e.value.constructors.map fun c =>
    (s!"{e.value.name.value}.{c.value.name.value}", c.value.name.span)

/-- A contract's fields, and the terms (functions, the constructors of its enums) and the types
(aliases, enums) declared in it. -/
def checkContractMembers (c : ContractDecl) : List Diagnostic :=
  let fields := c.value.members.filterMap fun m => match m.value with
    | .field f => some (memberEntry f.value.name)
    | _ => none
  let terms := c.value.members.flatMap fun m => match m.value with
    | .function f => [memberEntry f.value.signature.name]
    | .enum e => constructorEntries e
    | _ => []
  let types := c.value.members.filterMap fun m => match m.value with
    | .typeAlias a => some (memberEntry a.value.name)
    | .enum e => some (memberEntry e.value.name)
    | _ => none
  checkMemberNames "field" fields ++ checkMemberNames "term" terms ++
    checkMemberNames "type" types

/-- The one-component names a type spells, where a type parameter can stand. A type nested
deeper than `fuel` gives `none`. -/
def typeVariableNames : Nat → TypeExprValue → Option (List String)
  | 0, _ => none
  | fuel + 1, .named name arguments => do
    let own := if name.value.components.tail.isEmpty then [name.value.components.head.value]
      else []
    let inner ← ((arguments.map fun list => list.elements.toList).getD []).mapM
      (typeVariableNames fuel ·.value)
    return own ++ inner.flatten
  | fuel + 1, .mapping _ _ key value => do
    return (← typeVariableNames fuel key.value) ++ (← typeVariableNames fuel value.value)
  | fuel + 1, .proxy _ inner | fuel + 1, .comptime _ _ inner | fuel + 1, .array inner _ =>
    typeVariableNames fuel inner.value
  | fuel + 1, .function _ parameters returns => do
    let ps ← parameters.elements.mapM (typeVariableNames fuel ·.value)
    let rs ← ((returns.map (·.elements)).getD []).mapM (typeVariableNames fuel ·.value)
    return ps.flatten ++ rs.flatten
  | fuel + 1, .tuple elements => do
    return (← elements.mapM (typeVariableNames fuel ·.value)).flatten
  | _ + 1, .error => return []

/-- `SC0126`: an impl's type parameter that neither its head nor its `where` clause spells, as
upstream counts the written occurrences before aliases are expanded (`check_impl_parameters`).
A repeated parameter is reported once, at its first spelling. A type nested too deep to read
reports nothing. -/
def checkImplParameters (i : ImplDecl) : List Diagnostic :=
  let types := i.value.headArguments.elements.toList ++
    ((i.value.whereClause.map fun w => w.predicates.toList.flatMap fun p =>
      p.subject :: ((p.arguments.map (·.elements.toList)).getD [])).getD [])
  match types.mapM (typeVariableNames 256 ·.value) with
  | none => []
  | some names =>
    let spelled := names.flatten
    let parameters := genericNames i.value.genericParameters
    parameters.zipIdx.filterMap fun (p, index) =>
      if spelled.contains p.value || (parameters.take index).any (·.value == p.value) then none
      else some ⟨"SC0126", p.span, s!"unused impl type parameter '{p.value}'", none, []⟩

/-- Every list of names a declaration binds: each parameter list and type parameter list of it
and of its methods and members, as upstream checks a list (`check_list_names`, `SC0124`), and
its members, as upstream's scope builder checks them (`SC0108`); and an impl's type parameters
its head and `where` clause leave unused (`SC0126`). This entry covers bodyless trait headers as
well as executable declarations. -/
def checkDeclarationParameters (item : TopItem) : List Diagnostic :=
  match item.value with
  | .function f => checkSignatureLists f.value.signature
  | .trait t => checkTypeParameterList t.value.genericParameters.elements.toList ++
      t.value.methods.flatMap (fun m => checkSignatureLists m.value.signature) ++
      checkMemberNames "term" (t.value.methods.map fun m => memberEntry m.value.signature.name)
  | .impl i => checkTypeParameterList (genericNames i.value.genericParameters) ++
      i.value.methods.flatMap (fun m => checkSignatureLists m.value.declaration.value.signature) ++
      checkMemberNames "term"
        (i.value.methods.map fun m => memberEntry m.value.declaration.value.signature.name) ++
      checkImplParameters i
  | .contract c => checkTypeParameterList (genericNames c.value.genericParameters) ++
      c.value.members.flatMap (fun m => match m.value with
        | .function f => checkSignatureLists f.value.signature
        | .constructor f => checkParameterList f.value.parameters
        | .fallback f => checkParameterList f.value.parameters
        | .typeAlias a => checkTypeDeclarationLists (.typeAlias a)
        | .enum e => checkTypeDeclarationLists (.enum e)
        | _ => []) ++
      checkContractMembers c
  | .enum e => checkTypeDeclarationLists (.enum e) ++ checkMemberNames "term" (constructorEntries e)
  | value => checkTypeDeclarationLists value

private def exportName (name : ExportName) : Identifier × List Identifier :=
  match name.value with
  | .wildcard marker => ({ span := marker, value := "*" }, [])
  | .identifier n (some ⟨_, .named cs⟩) => (n, cs.head :: cs.tail)
  | .identifier n _ => (n, [])
  | .operator spelling => (spelling, [])

private def localExportItem (item : LocalExportItem) : Identifier × List Identifier :=
  match item.value with
  | .name name => exportName name
  | .moduleWildcard path _ =>
    let text := ".".intercalate (path.value.components.head :: path.value.components.tail |>.map
      (·.value))
    ({ span := item.span, value := s!"{text}.*" }, [])

/-- `SC0124`: a name or a wildcard written twice in one export list, and a constructor written
twice in one exported type's constructor list, at the later one, as upstream's
`validate_export_lists` refuses them. A wildcard counts as written: `*` twice, or `m.*` twice. -/
def checkExportList (declaration : ExportDecl) : List Diagnostic :=
  let entries := match declaration.value with
    | .local items => items.elements.map localExportItem
    | .itemsFrom _ ⟨_, .selected names⟩ => names.elements.map exportName
    | _ => []
  checkNameList "export list" (entries.map (·.1)) ++
    entries.flatMap fun (_, constructors) => checkNameList "constructor list" constructors

/-- `SC0258`: a field or constructor argument of an enum or struct whose type is `comptime<T>` at
its top, also through an alias, at the type, as upstream's `comptime_fields` refuses it; the
types resolve in `environment`. `comptime<T>` inside a type argument is not a field's stage. -/
def checkComptimeFields (environment : ProgramEnvironment) (declaration : ProgramDeclaration) :
    List Diagnostic :=
  match declaration.source.value with
  | .enum e =>
    let scope := ProgramTypeScope.ofDeclaration declaration
    e.value.constructors.flatMap fun c =>
      let fields := (c.value.fields.map (·.elements)).getD []
      fields.zipIdx.filterMap fun (field, index) =>
        match resolveProgramTypeExpr environment scope field with
        | .ok (.comptime _) =>
          let what := match c.value.fieldNames.bind (·[index]?) with
            | some name => s!"field `{name.value}`"
            | none => s!"argument {index + 1} of constructor `{c.value.name.value}`"
          some ⟨"SC0258", field.span, s!"{what} cannot have a comptime type", none, []⟩
        | _ => none
  | _ => []

/-- The dispatch name types a module's contracts generate (`Prepared.dispatchName`), each with
the name of the first public method that generates it: one for each public function of a
contract without a function `main`, except one named `fallback`. -/
def dispatchNameTypes (items : List TopItem) : List (String × SourceSpan) :=
  items.foldl (fun found item => match item.value with
    | .contract c =>
      let hasMain := c.value.members.any fun m => match m.value with
        | .function f => f.value.signature.name.value == "main"
        | _ => false
      if hasMain then found else
      c.value.members.foldl (fun found m => match m.value with
        | .function f =>
          let signature := f.value.signature
          if signature.modifiers.publicMarker.isNone || signature.name.value == "fallback" then
            found
          else
            let name := Prepared.dispatchName c.value.name.value signature.name.value
            if found.any (·.1 == name) then found else found ++ [(name, signature.name.span)]
        | _ => found) found
    | _ => found) []

/-- `SC0229`: a type, alias, trait or contract of a module, or a type or alias of one of its
contracts, named as a dispatch name type the module's contracts generate, at its name and related
to the method that generates the name, as upstream's `dispatch_name_collision_diagnostics`
refuses it. -/
def checkDispatchNameCollisions (items : List TopItem) : List Diagnostic :=
  let reserved := dispatchNameTypes items
  let collide (name : Identifier) : List Diagnostic :=
    match reserved.find? (·.1 == name.value) with
    | some (_, method) =>
      [⟨"SC0229", name.span, s!"duplicate type definition: {name.value}", some method, []⟩]
    | none => []
  if reserved.isEmpty then [] else
  items.flatMap fun item => match item.value with
    | .enum e => collide e.value.name
    | .typeAlias a => collide a.value.name
    | .trait t => collide t.value.name
    | .contract c => collide c.value.name ++ c.value.members.flatMap fun m => match m.value with
      | .enum e => collide e.value.name
      | .typeAlias a => collide a.value.name
      | _ => []
    | _ => []

/-- The data type at the head of a type, applied or not. -/
private def headDataType? : TypeSystem.Ty → Option Resolved.DeclarationId
  | .application function _ => headDataType? function
  | .constructor (.declaration id) => some id
  | _ => none

/-- The data types that an implementation of the trait `Generic` names at its head, each with the
module the implementation is in and the trait it implements: the module's trait of the name, or
else its imported one. An implementation whose trait or head does not resolve is left out, the
signatures report it, and so is one the compiler derived (`derivedDeclaration`). -/
def manualGenericHeads (environment : ProgramEnvironment) :
    List (Workspace.ModuleId × Resolved.DeclarationId × Resolved.DeclarationId) :=
  environment.modules.flatMap fun module =>
    let imported := (buildProgramImports environment module.id).toOption
    let trait? := fun (name : String) =>
      match environment.localTraitsNamed module.id name with
      | [] => imported.bind fun v => ProgramEnvironment.uniqueDeclaration? (v.traitsNamed name)
      | own => ProgramEnvironment.uniqueDeclaration? own
    (environment.declarationsIn module.id).filterMap fun d => do
      let .impl i := d.source.value | none
      guard (!derivedDeclaration environment d.id)
      let trait ← trait? i.value.traitName.value
      guard (trait.kind == .trait && trait.name == some "Generic" &&
        trait.id.moduleId.library == .standard && trait.id.moduleId.path.render == "Generic")
      let subject := i.value.headArguments.elements.head
      let type ← (resolveProgramTypeExpr environment (ProgramTypeScope.ofDeclaration d)
        subject).toOption
      return (module.id, trait.id, ← headDataType? type)

/-- `SC0227`: a data type of a module that sees std’s trait `Generic`, implemented by hand for it in
the module or in one the module imports or re-exports, directly or through others, without the
module's `pragma no-generic-instance-for` naming it, at its name, as upstream's
`generic_derivation_diagnostics` refuses it: the compiler would derive another implementation. -/
def checkManualGeneric (environment : ProgramEnvironment)
    (modules : List ProgramModule := environment.modules) : List Diagnostic :=
  let manual := manualGenericHeads environment
  if manual.isEmpty then [] else
  modules.flatMap fun module =>
    let generic := (buildProgramImports environment module.id).toOption.bind fun v =>
      v.standardGeneric? environment module.id
    match generic with
    | none => []
    | some generic =>
      let visible := reachableProgramModules environment module.id
      let excluded := module.source.items.flatMap fun item => match item.value with
        | .pragmaDecl p =>
          if p.value.name.value == "no-generic-instance-for" then p.value.items.map (·.value)
          else []
        | _ => []
      (environment.declarationsIn module.id).filterMap fun d => do
        let .enum e := d.source.value | none
        let name := e.value.name.value
        guard (!excluded.contains name)
        guard (manual.any fun (owner, trait, type) =>
          visible.contains owner && trait == generic.id && type == d.id)
        return ⟨"SC0227", e.value.name.span, s!"type '{name}' has a manual Generic impl but " ++
          s!"no 'pragma no-generic-instance-for {name}'; add the pragma to suppress " ++
          "auto-derivation", none, []⟩

/-- An implementation's head as written: its trait's name through its arguments' `>`. -/
def implementationHead (source : ImplDecl) : SourceSpan :=
  SourceSpan.cover source.value.traitName.span source.value.headArguments.span

/-- A generated overlap points back to the data declaration. An orphan is
reported at the written head alone. -/
def signatureDiagnostic (environment : ProgramEnvironment) :
    ProgramSignatureError → Option Diagnostic
  | .overlappingImplementation id prior => do
    guard (derivedDeclaration environment prior)
    let written ← environment.declaration? id
    let .impl i := written.source.value | none
    let generated ← environment.declaration? prior
    let related := (environment.declarationsIn prior.moduleId).findSome? fun d => do
      let .enum e := d.source.value | none
      guard (e.span == generated.source.span)
      return e.value.name.span
    return ⟨"SC0218", implementationHead i, "overlapping implementations",
      some (related.getD generated.source.span), []⟩
  | .orphanImplementation id => do
    let d ← environment.declaration? id
    let .impl i := d.source.value | none
    return ⟨"SC0246", implementationHead i,
      s!"impl of `{i.value.traitName.value}` must be defined next to its trait or its type",
      none, []⟩
  | _ => none

/-- The checks of the program's declarations and export lists as written, before signatures are
formed: `checkDeclarationParameters` on each declaration, each module's export lists and the
names its contracts' dispatch name types take, the fields of `comptime` type, which need the
environment to read an alias, the module's and each contract's own, each contract's in its
scope, the data types that contain themselves (`DataRecursion.check`), the data types with a
`Generic` implementation by hand that the compiler would derive again (`checkManualGeneric`),
and the names each contract's generated code spells that name nothing
(`GeneratedNames.undefinedNames`). They come before the signatures, whose implementation checks
(the orphan rule among them) upstream runs only on a module whose names resolve. -/
def declarations (environment : ProgramEnvironment) : List Diagnostic :=
  environment.declarations.flatMap (fun d => checkDeclarationParameters d.source) ++
    environment.modules.flatMap (fun m => m.source.items.flatMap fun item =>
      match item.value with
      | .exportDecl e => checkExportList e
      | _ => []) ++
    environment.modules.flatMap (fun m => checkDispatchNameCollisions m.source.items) ++
    environment.declarations.flatMap (checkComptimeFields environment) ++
    (DataRecursion.contractScopes environment).flatMap (fun (scope, added) =>
      added.flatMap (checkComptimeFields scope)) ++
    DataRecursion.check environment ++
    checkManualGeneric environment ++
    environment.declarations.flatMap (fun d => match d.source.value with
      | .contract c => GeneratedNames.undefinedNames environment d.id.moduleId c
      | _ => [])

/-- `declarations` for what a project adds to a checked std: `declarations`, held by `modules`, the
last of `environment`'s. Each check reads the whole environment and reports on the added part
alone; std's declarations were checked with std, and none of them can see a project's. -/
def addedDeclarations (environment : ProgramEnvironment) (modules : List ProgramModule)
    (declarations : List ProgramDeclaration) : List Diagnostic :=
  declarations.flatMap (fun d => checkDeclarationParameters d.source) ++
    modules.flatMap (fun m => m.source.items.flatMap fun item =>
      match item.value with
      | .exportDecl e => checkExportList e
      | _ => []) ++
    modules.flatMap (fun m => checkDispatchNameCollisions m.source.items) ++
    declarations.flatMap (checkComptimeFields environment) ++
    (DataRecursion.contractScopes environment modules).flatMap (fun (scope, added) =>
      added.flatMap (checkComptimeFields scope)) ++
    DataRecursion.checkAdded environment modules declarations ++
    checkManualGeneric environment modules ++
    declarations.flatMap (fun d => match d.source.value with
      | .contract c => GeneratedNames.undefinedNames environment d.id.moduleId c
      | _ => [])

end Solcore.Frontend.SourceChecks
