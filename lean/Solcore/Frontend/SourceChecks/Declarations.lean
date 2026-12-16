import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.SourceChecks.DataRecursion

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

/-- The checks of the program's declarations and export lists as written, before signatures are
formed: `checkDeclarationParameters` on each declaration, each module's export lists, the
fields of `comptime` type, which need the environment to read an alias, the module's and each
contract's own, each contract's in its scope, and the data types that contain themselves
(`DataRecursion.check`). -/
def declarations (environment : ProgramEnvironment) : List Diagnostic :=
  environment.declarations.flatMap (fun d => checkDeclarationParameters d.source) ++
    environment.modules.flatMap (fun m => m.source.items.flatMap fun item =>
      match item.value with
      | .exportDecl e => checkExportList e
      | _ => []) ++
    environment.declarations.flatMap (checkComptimeFields environment) ++
    (DataRecursion.contractScopes environment).flatMap (fun (scope, added) =>
      added.flatMap (checkComptimeFields scope)) ++
    DataRecursion.check environment

end Solcore.Frontend.SourceChecks
