import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.Prepared.Module

/-! The Rust compiler's `data_recursion` check rejects a data type that contains itself (`SC0261`).

A position of a field's type is stored when a value of the data type holds a value there: the
field's type itself, each component of a product, the parameters and result of a function type,
the type under `comptime`, and the `j`-th argument of a data type that stores its `j`-th
parameter. Which parameters each data type stores is the least fixed point over the program's
data types. A data type contains the data types at the stored positions of its fields; one that
reaches itself through such steps is refused, whether or not it is used. `memory<t>`, `storage<t>`
and the other types std declares with a `word` or nothing store no parameter, so recursion
through them stays allowed. -/
namespace Solcore.Frontend.SourceChecks.DataRecursion
open Syntax

/-- A data type of the program, `enum` or `struct`, with each field's written type and resolved
type, constructors and then fields in source order. A part of a field's type that does not resolve
is an error type there (`resolvedParts`): the signatures report it. -/
structure DataType where
  declaration : ProgramDeclaration
  fields : List (TypeExpr × TypeSystem.Ty)

/-- `type` with each part that does not resolve written as an error type, the largest such part
whose own parts cannot make it resolve, as the Rust compiler skips only the part in error: a
product's or a function's other parts, and a data type's other arguments, are still read. -/
private def resolvedParts (environment : ProgramEnvironment) (scope : ProgramTypeScope) :
    Nat → TypeExpr → TypeExpr
  | 0, type => ⟨type.span, .error⟩
  | fuel + 1, type =>
    let resolves (t : TypeExpr) := (resolveProgramTypeExpr environment scope t).toBool
    if resolves type then type else
    let part := resolvedParts environment scope fuel
    let parts : TypeExprValue := match type.value with
      | .named name arguments => .named name (arguments.map fun a => { a with elements := a.elements.map part })
      | .mapping keyword span key value => .mapping keyword span (part key) (part value)
      | .proxy marker inner => .proxy marker (part inner)
      | .function keyword parameters returns =>
        .function keyword { parameters with elements := parameters.elements.map part }
          (returns.map fun r => { r with elements := r.elements.map part })
      | .comptime keyword span inner => .comptime keyword span (part inner)
      | .tuple elements => .tuple (elements.map part)
      | .array element brackets => .array (part element) brackets
      | .error => .error
    if resolves ⟨type.span, parts⟩ then ⟨type.span, parts⟩ else ⟨type.span, .error⟩

/-- Resolve a written alias at the same lookup boundary as the field. -/
private def aliasAt? (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (path : List String) : Option ProgramDeclaration := do
  let name ← path.getLast?
  let candidates ← if path.length == 1 then do
      guard (!scope.genericParameters.contains name)
      let own := env.localTypesNamed scope.currentModule name
      if own.isEmpty then
        let imports ← (buildProgramImports env scope.currentModule).toOption
        pure (imports.typesNamed name)
      else pure own
    else do
      let imports ← (buildProgramImports env scope.currentModule).toOption
      pure (imports.typesInNamespacePathNamed path.dropLast name)
  let d ← ProgramEnvironment.uniqueDeclaration? candidates
  guard (d.kind == .typeAlias)
  return d

private def fieldParts (t : TypeExpr) : List TypeExpr :=
  match t.value with
  | .named _ args => (args.map (·.elements.toList)).getD []
  | .mapping _ _ k v => [k, v]
  | .proxy _ a | .comptime _ _ a | .array a _ => [a]
  | .tuple ts => ts
  | .function _ ps rs => ps.elements ++ (rs.map (·.elements)).getD []
  | .error => []

/-- Alias failures point at the alias declaration, including a renamed import. -/
private def aliasError? (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (t : TypeExpr) (nodes : Nat) : ProgramTypeResolutionError → Option Diagnostic
  | .cyclicTypeAlias ids => do
    let d ← env.declaration? (← ids.head?)
    let .typeAlias a := d.source.value | none
    return ⟨"SC0215", a.value.name.span, s!"cyclic type synonym {a.value.name.value}", none, []⟩
  | .typeArityMismatch path _ actual => do
    let d ← aliasAt? env scope path
    let .typeAlias a := d.source.value | none
    let arity := (a.value.parameters.map (·.elements.length)).getD 0
    let given := actual - (d.genericParameters.length - arity)
    return ⟨"SC0216", a.value.name.span,
      s!"type synonym arity mismatch for {a.value.name.value}: expected {arity}, got {given}", none, []⟩
  | .aliasExpansionLimit =>
    let atAlias := (constructorFieldExpansionOwner? env scope t nodes).bind fun d =>
      match d.source.value with
      | .typeAlias a => some a.value.name.span
      | _ => none
    let moduleSpan := (env.modules.find? (·.id == scope.currentModule)).map (·.source.span)
    some ⟨"SC0243", atAlias.getD (moduleSpan.getD t.span),
      s!"type synonym expansion exceeded {defaultProgramTypeAliasExpansionFuel} type nodes", none, []⟩
  | _ => none

/-- Also visit malformed siblings when ordinary resolution stopped at the first one. -/
private def aliasErrors (env : ProgramEnvironment) (scope : ProgramTypeScope) :
    Nat → Nat → TypeExpr → ProgramTypeResolutionError → List Diagnostic
  | 0, _, _, _ => []
  | fuel + 1, nodes, t, error =>
    let here := (aliasError? env scope t nodes error).toList
    if error == .aliasExpansionLimit then here else
    here ++ (fieldParts t).flatMap fun child =>
      match resolveProgramTypeExpr env scope child with
      | .ok _ => []
      | .error e => aliasErrors env scope fuel defaultProgramTypeAliasExpansionFuel child e

/-- Resolve every constructor in its defining scope. Keep usable parts on a
local error. Once the shared budget is exhausted the remaining fields of
this constructor are error types. -/
private def readTypes (environment : ProgramEnvironment) (declarations : List ProgramDeclaration) :
    List DataType × List Diagnostic := Id.run do
  let mut types := #[]
  let mut errors := #[]
  for declaration in declarations do
    let .enum e := declaration.source.value | continue
    let scope := ProgramTypeScope.ofDeclaration declaration
    let mut fields := #[]
    for c in e.value.constructors do
      let mut nodes := defaultProgramTypeAliasExpansionFuel
      for field in (c.value.fields.map (·.elements)).getD [] do
        match resolveConstructorField environment scope field nodes with
        | .ok (ty, left) =>
          fields := fields.push (field, ty)
          nodes := left
        | .error err =>
          let fuel := field.span.length + 1
          errors := errors ++ (aliasErrors environment scope fuel nodes field err).toArray
          if err == .aliasExpansionLimit then break
          let recovered := resolvedParts environment scope fuel field
          if let .ok (ty, left) := resolveConstructorField environment scope recovered nodes then
            fields := fields.push (field, ty)
            nodes := left
    types := types.push (DataType.mk declaration fields.toList)
  return (types.toList, errors.toList.eraseDups)

def dataTypesOf (environment : ProgramEnvironment) (declarations : List ProgramDeclaration) :
    List DataType :=
  (readTypes environment declarations).1

/-- Each contract's local types and aliases, with the environment its local data types are
resolved in, with the same shadowing as `Prepared.Contract.surface`.
A module that cannot be prepared has none here; the contract checks report it. The contracts are
those of `modules`, by default the program's. -/
def contractScopes (environment : ProgramEnvironment)
    (modules : List ProgramModule := environment.modules) :
    List (ProgramEnvironment × List ProgramDeclaration) :=
  modules.flatMap fun module =>
    if !module.source.items.any (fun item => match item.value with
      | .contract _ => true
      | _ => false) then [] else
    match Prepared.prepareModule module with
    | .error _ => []
    | .ok m =>
      m.declarations.filterMap fun d => match d.head with
        | .contract _ _ =>
          let added := m.declarations.filterMap (m.additionalType? d.origin.key)
          some (m.localTypeScope environment d.origin.key, added)
        | _ => none

/-- Each data type's stored parameters, by index. -/
abbrev Stores := List (Resolved.DeclarationId × List Nat)

private def Stores.stores (s : Stores) (id : Resolved.DeclarationId) (index : Nat) : Bool :=
  match s.find? fun entry => decide (entry.1 = id) with
  | some entry => entry.2.contains index
  | none => false

/-- What a stored position holds: a type parameter, or a declared type at its head. -/
inductive Occurrence where
  | parameter (id : TypeSystem.TypeParameterId)
  | declared (id : Resolved.DeclarationId)
  deriving DecidableEq

/-- A type application's head and how many arguments it has. -/
private def headOf : TypeSystem.Ty → TypeSystem.Ty × Nat
  | .application function _ => let (head, count) := headOf function; (head, count + 1)
  | type => (type, 0)

/-- What the stored positions of `type` hold, outer type first and then its stored arguments left
to right. A built-in type constructor stores no argument, and a mapping or a proxy nothing. -/
def stored (s : Stores) : TypeSystem.Ty → List Occurrence
  | .parameter id => [.parameter id]
  | .constructor (.declaration id) => [.declared id]
  | .application function argument =>
    let keep := match headOf function with
      | (.constructor (.declaration id), index) => s.stores id index
      | _ => false
    stored s function ++ if keep then stored s argument else []
  | .product first second => stored s first ++ stored s second
  | .function parameter result => stored s parameter ++ stored s result
  | .comptime inner => stored s inner
  | _ => []

/-- The least fixed point over `types`, from "stores nothing", with `base` for the data types
outside them, which cannot contain these. Each round but the last adds a parameter, so one round
more than the number of parameters reaches it. -/
def stores (base : Stores) (types : List DataType) : Stores := Id.run do
  let parameters := types.foldl (fun n t => n + t.declaration.genericParameters.length) 0
  let mut current : Stores := types.map fun t => (t.declaration.id, [])
  for _ in [0:parameters + 1] do
    let next : Stores := types.map fun t =>
      let id := t.declaration.id
      (id, (List.range t.declaration.genericParameters.length).filter fun index =>
        t.fields.any fun (_, type) =>
          (stored (current ++ base) type).contains (.parameter ⟨id, index⟩))
    if next == current then break
    current := next
  return current ++ base

/-- The data types at a field's stored positions, in walk order, each once. -/
private def contained (s : Stores) (isData : Resolved.DeclarationId → Bool)
    (type : TypeSystem.Ty) : List Resolved.DeclarationId :=
  (stored s type).foldl (fun found o => match o with
    | .declared id => if isData id && !found.contains id then found ++ [id] else found
    | .parameter _ => found) []

/-- The shortest path of "contains" steps from `start` to `goal`, both ends included, taking each
type's contained types in walk order; breadth first, so each type is visited once. -/
private def pathTo (edges : Resolved.DeclarationId → List Resolved.DeclarationId)
    (fuel : Nat) (start goal : Resolved.DeclarationId) : Option (List Resolved.DeclarationId) :=
  Id.run do
    -- Each entry is a path, reversed: the last type reached first.
    let mut frontier : List (List Resolved.DeclarationId) := [[start]]
    let mut seen : List Resolved.DeclarationId := [start]
    for _ in [0:fuel] do
      let mut next := []
      for path in frontier do
        let here := path.headD start
        if decide (here = goal) then return some path.reverse
        for id in edges here do
          unless seen.contains id do
            seen := seen ++ [id]
            next := next ++ [id :: path]
      if next.isEmpty then return none
      frontier := next
    return none

/-- The span the Rust compiler labels: the field's written type, a function type with a returns
clause from its parameter list on, and a type in parentheses alone the type itself. -/
private def fieldSpan : Nat → TypeExpr → SourceSpan
  | 0, field => field.span
  | fuel + 1, field => match field.value with
    | .function _ parameters (some _) => SourceSpan.cover parameters.span field.span
    | .tuple [inner] => fieldSpan fuel inner
    | _ => field.span

private def typeName (environment : ProgramEnvironment) (id : Resolved.DeclarationId) : String :=
  ((environment.declaration? id).bind (·.name)).getD "?"

/-- The note the Rust compiler adds when a data type contains itself through others: each "contains"
step of the cycle, from the type through the one its field contains back to it, the last after
"and", on a line of its own. None for a type whose field contains it directly. -/
def cycleNote (cycle : List String) : Option String :=
  let steps := (cycle.zip cycle.tail).map fun (a, b) => s!"`{a}` contains `{b}`"
  match steps.reverse with
  | last :: rest@(_ :: _) => some s!"\nnote: {", ".intercalate rest.reverse}, and {last}"
  | _ => none

/-- The stores of `types` over `base`, and a diagnostic for each of `types` that contains itself, at
the first field, in source order, whose stored positions hold a data type from which it is reached
again, with the cycle in the Rust compiler's note format (`cycleNote`). A cycle runs only through
`types`. -/
def analyze (environment : ProgramEnvironment) (base : Stores) (types : List DataType) :
    Stores × List Diagnostic :=
  let ids := types.map (·.declaration.id)
  let isData (id : Resolved.DeclarationId) := ids.contains id
  let s := stores base types
  let edges (id : Resolved.DeclarationId) : List Resolved.DeclarationId :=
    match types.find? fun t => decide (t.declaration.id = id) with
    | some t => t.fields.foldl (fun found (_, type) =>
        found ++ (contained s isData type).filter (!found.contains ·)) []
    | none => []
  let fuel := types.length + 1
  (s, types.filterMap fun t =>
    let id := t.declaration.id
    let back := t.fields.findSome? fun (field, type) =>
      (contained s isData type).findSome? fun first =>
        (pathTo edges fuel first id).map fun path => (field, path)
    back.map fun (field, path) =>
      -- A type is nested in parentheses fewer times than its span has bytes.
      ⟨"SC0261", fieldSpan (field.span.endByte - field.span.startByte) field,
        s!"data type `{typeName environment id}` contains itself" ++
          (cycleNote ((id :: path).map (typeName environment))).getD "", none, []⟩)

private def checkScope (env : ProgramEnvironment) (base : Stores)
    (decls : List ProgramDeclaration) : Stores × List Diagnostic :=
  let (types, errors) := readTypes env decls
  let (s, cycles) := analyze env base types
  (s, errors ++ cycles)

/-- `SC0261` over the program's data types, std's, each library's and each contract's local
ones. A module's data type cannot contain a contract's, so the program's are checked first and
each contract's over their stores. -/
def check (environment : ProgramEnvironment) : List Diagnostic :=
  let (s, program) := checkScope environment [] environment.declarations
  program ++ (contractScopes environment).flatMap fun (scope, added) =>
    (checkScope scope s added).2

/-- `check` for what a project adds to a checked std: `declarations`, held by `modules`, the last
of `environment`'s. The earlier data types give their stores and are not checked again: none
of them can contain an added one. -/
def checkAdded (environment : ProgramEnvironment) (modules : List ProgramModule)
    (declarations : List ProgramDeclaration) : List Diagnostic :=
  let ids := declarations.map (·.id)
  let earlier := environment.declarations.filter fun d => !ids.contains d.id
  let base := stores [] (dataTypesOf environment earlier)
  let (s, program) := checkScope environment base declarations
  program ++ (contractScopes environment modules).flatMap fun (scope, added) =>
    (checkScope scope s added).2

end Solcore.Frontend.SourceChecks.DataRecursion
