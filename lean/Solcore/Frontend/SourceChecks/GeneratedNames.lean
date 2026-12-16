import Solcore.Frontend.SourceChecks.Body
import Solcore.Frontend.SourceChecks.DataRecursion
import Solcore.Frontend.ProgramTypeResolution

/-! `SC0239`: the code the compiler generates for a contract (its dispatch, its deployment and the
adapters of its public functions) spells names of std and `std.dispatch` unqualified, and
resolves them in the contract's module as a reference written there would be resolved. A name
that resolves to another definition is refused at the member whose generated code needs it, as
upstream's `prepare/generated_names.rs` refuses it. A name that names nothing in the module is
refused as upstream's resolution of the generated code refuses it (`SC0101`, `SC0103`, `SC0105`),
where that code is (`undefinedNames`), with the declaration checks: upstream resolves the
generated code with the module's, before its implementations' checks. A name that resolves to
more than one definition is left to the checks of the generated code. -/
namespace Solcore.Frontend.SourceChecks.GeneratedNames
open Syntax

/-- A name the generated code spells. `proxyValue` and `memoryValue` are the constructors
`Proxy` and `memory` as values; `exec` is `RunContract.exec`. -/
inductive Name where
  | tupleValue | abiTuple | sigString | methodFields | methodElement | proxy | proxyValue
  | memory | memoryValue | bytes | memoryWordReader | decode | string | word | payable
  | nonPayable | method | contract | fallback | runContract | exec | defaultFallback
  deriving Repr, BEq, DecidableEq

def Name.text : Name → String
  | .tupleValue => "TupleValue" | .abiTuple => "ABITuple" | .sigString => "SigString"
  | .methodFields => "MethodFields" | .methodElement => "MethodElement"
  | .proxy | .proxyValue => "Proxy" | .memory | .memoryValue => "memory" | .bytes => "bytes"
  | .memoryWordReader => "MemoryWordReader" | .decode => "abi_decode" | .string => "string"
  | .word => "word" | .payable => "Payable" | .nonPayable => "NonPayable" | .method => "Method"
  | .contract => "Contract" | .fallback => "Fallback" | .runContract => "RunContract"
  | .exec => "RunContract.exec" | .defaultFallback => "fallback_default_implementation"

/-- Whether the generated code spells the name as a value (a function or a constructor) rather
than as a type or a trait. -/
def Name.isValue : Name → Bool
  | .method | .contract | .fallback | .memoryValue | .decode | .defaultFallback | .proxyValue
  | .exec => true
  | _ => false

/-- Whether the generated code calls the name, rather than spelling it as a value alone: a callee
finds a function before a field of the contract, a value the field first. -/
def Name.isCallee : Name → Bool
  | .method | .contract | .fallback | .memoryValue | .decode => true
  | _ => false

/-- What a name resolves to in a contract's module. -/
inductive Resolution where
  | declaration (declaration : ProgramDeclaration)
  /-- The constructor at `index` of a data declaration. -/
  | constructor (owner : ProgramDeclaration) (index : Nat)
  /-- A method of a trait. -/
  | method (trait : ProgramDeclaration)
  /-- A builtin type: no declaration has the name. -/
  | builtin
  /-- One of the contract's fields, type parameters or type members, at its name. -/
  | contractName (span : SourceSpan)

/-- The span of a declaration's name. -/
def nameSpan (declaration : ProgramDeclaration) : SourceSpan :=
  match declaration.source.value with
  | .enum e => e.value.name.span
  | .trait t => t.value.name.span
  | .function f => f.value.signature.name.span
  | .typeAlias a => a.value.name.span
  | .contract c => c.value.name.span
  | _ => declaration.source.span

/-- The only element, or none. -/
private def single? {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

/-- The constructors of the declarations named `name`, with their indexes. -/
private def constructorsNamed (declarations : List ProgramDeclaration) (name : String) :
    List Resolution :=
  declarations.filterMap fun d =>
    if d.kind == .enum then
      ((ProgramDeclaration.constructorNames d).idxOf? name).map (.constructor d)
    else none

/-- A kind of name a contract declares. -/
inductive Own where
  | field | function | constructor | type

/-- The contract's own names of a kind: its fields, its functions, the constructors of its own data
types that have the data type's name (the only ones a name alone reaches), or its type parameters
and type members, each at its name. -/
def contractNames (contract : ContractDecl) : Own → List (String × SourceSpan)
  | .field => contract.value.members.filterMap fun m => match m.value with
    | .field f => some (f.value.name.value, f.value.name.span)
    | _ => none
  | .function => contract.value.members.filterMap fun m => match m.value with
    | .function f => some (f.value.signature.name.value, f.value.signature.name.span)
    | _ => none
  | .constructor => contract.value.members.flatMap fun m => match m.value with
    | .enum e => (e.value.constructors.filter (·.value.name.value == e.value.name.value)).map
        fun c => (c.value.name.value, c.value.name.span)
    | _ => []
  | .type =>
    ((contract.value.genericParameters.map (·.elements.toList)).getD []).map
        (fun p => (p.value, p.span)) ++
      contract.value.members.filterMap fun m => match m.value with
        | .enum e => some (e.value.name.value, e.value.name.span)
        | .typeAlias a => some (a.value.name.value, a.value.name.span)
        | _ => none

/-- A contract's own scope: the environment its own types resolve in, the program's with the
contract's local data types and aliases among its declarations, as `Prepared.Contract.surface`
scopes it; the scope of the contract's declaration; and those local declarations. -/
structure ContractScope where
  environment : ProgramEnvironment
  scope : ProgramTypeScope
  added : List ProgramDeclaration

/-- The contract's own scope; none when its module cannot be prepared. -/
def contractScope (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) : Option ContractScope := do
  let written ← environment.modules.find? fun m => decide (m.id = module)
  let m ← (Prepared.prepareModule written).toOption
  let d ← m.declarations.find? fun d => match d.head with
    | .contract c _ => c.value.name.span == contract.value.name.span
    | _ => false
  let declaration ← environment.declarations.find? fun e => match e.source.value with
    | .contract c => c.value.name.span == contract.value.name.span
    | _ => false
  let added := m.declarations.filterMap (m.additionalType? d.origin.key)
  let ids := added.map (·.id)
  pure ⟨{ environment with declarations :=
    environment.declarations.filter (fun e => !ids.contains e.id) ++ added },
    ProgramTypeScope.ofDeclaration declaration, added⟩

/-- The first level with a definition of the name: its only one, or none when it has more. -/
private def firstLevel : List (List Resolution) → Option Resolution
  | [] => none
  | [] :: rest => firstLevel rest
  | [hit] :: _ => some hit
  | _ :: _ => none

/-- Resolve one spelling in the contract's module, as upstream resolves a reference written in the
contract (`inContract`) or in the module. A type is the contract's type parameter or type member,
then the module's type or trait, then an imported one, then a builtin type; the contract's alias
is its declaration in `scope`, so that an alias of std's definition is std's (`isCanonical`). A
value is a function, the contract's, the module's, then an imported one, then a constructor that
has its data type's name, in the same order; the contract's field comes before the functions for
a value alone and after them for a callee, as upstream's `resolve_ident` and `resolve_call_ident`
order them. -/
def resolve (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) (inContract : Bool) (value : Bool) (name : String)
    (callee : Bool := false) (scope : Option ContractScope := none) : Option Resolution :=
  let own := fun (kind : Own) =>
    if inContract then ((contractNames contract kind).filter (·.1 == name)).map
      (fun (_, span) => Resolution.contractName span)
    else []
  -- A name the contract declares twice is refused by the member checks; its first is taken.
  let first := fun (hits : List Resolution) => hits.take 1
  let imported := match buildProgramImports environment module with
    | .ok visibility => some visibility
    | .error _ => none
  if !value then
    let parameter := inContract &&
      ((contract.value.genericParameters.map (·.elements.toList)).getD []).any (·.value == name)
    let alias := if inContract && !parameter then scope.bind fun l =>
      l.added.find? fun d => d.kind == .typeAlias && d.name == some name else none
    match alias, first (own .type) with
    | some d, _ => some (.declaration d)
    | none, hit :: _ => some hit
    | none, [] =>
      let local_ := (environment.localTypesNamed module name ++
        environment.localTraitsNamed module name).map .declaration
      match local_ with
      | [hit] => some hit
      | _ :: _ :: _ => none
      | [] => imported.bind fun visibility =>
        match (visibility.typesNamed name ++ visibility.traitsNamed name).map .declaration with
        | [hit] => some hit
        | [] => if name == "word" || name == "string" then some .builtin else none
        | _ => none
  else
    let functions := [first (own .function),
      (environment.localValuesNamed module name).map .declaration,
      (imported.map fun v => (v.valuesNamed name).map .declaration).getD []]
    let constructors := [first (own .constructor),
      constructorsNamed (environment.declarationsIn module) name,
      (imported.map fun v => constructorsNamed
        ((v.types.filter (·.constructors.contains name)).map (·.declaration)) name).getD []]
    let fields := [first (own .field)]
    firstLevel (if callee then functions ++ fields ++ constructors
      else fields ++ functions ++ constructors)

/-- Whether a declaration is std's of that kind and name in the module `path` (`["std"]` for std's
root module, `["std", "dispatch"]`). -/
def isStandard (declaration : ProgramDeclaration) (path : List String)
    (kind : ProgramDeclarationKind) (name : String) : Bool :=
  declaration.kind == kind && declaration.name == some name &&
    match standardModuleId? path with
    | some id => decide (declaration.id.moduleId = id)
    | none => false

/-- The module and kind of std's definition of a type or trait name. -/
def expected : Name → Option (List String × ProgramDeclarationKind)
  | .abiTuple | .proxy | .memory | .bytes | .memoryWordReader | .string => some (["std"], .enum)
  | .tupleValue | .payable | .nonPayable => some (["std", "dispatch"], .enum)
  | .sigString | .runContract | .methodFields | .methodElement =>
    some (["std", "dispatch"], .trait)
  | _ => none

/-- The names whose resolution may be a type alias of std's definition. -/
def followsAlias : Name → Bool
  | .tupleValue | .abiTuple | .payable | .nonPayable | .word | .string | .proxy | .memory
  | .bytes | .memoryWordReader => true
  | _ => false

/-- The head of a type application. -/
def head : TypeSystem.Ty → TypeSystem.Ty
  | .application function _ => head function
  | type => type

/-- Whether a resolution is std's definition of the name: the right kind of declaration in std's
root module or in `std.dispatch`, the first constructor of std's data type, a method of std's
`RunContract`, a builtin `word` or `string`, or a type alias whose body is one of these. -/
def isCanonical (environment : ProgramEnvironment) (name : Name) : Resolution → Bool
  | .builtin => name == .word || name == .string
  | .constructor owner index =>
    index == 0 && match name with
      | .proxyValue | .memoryValue => isStandard owner ["std"] .enum name.text
      | .method | .contract | .fallback => isStandard owner ["std", "dispatch"] .enum name.text
      | _ => false
  | .method trait => name == .exec && isStandard trait ["std", "dispatch"] .trait "RunContract"
  | .contractName _ => false
  | .declaration d =>
    match name with
    | .decode => isStandard d ["std"] .function name.text
    | .defaultFallback => isStandard d ["std", "dispatch"] .function name.text
    | _ =>
      match expected name with
      | some (path, kind) =>
        isStandard d path kind name.text ||
          (followsAlias name && d.kind == .typeAlias && aliasIsCanonical d path)
      | none => name == .word && d.kind == .typeAlias && aliasIsCanonical d []
where
  /-- An alias whose body is std's data type in `path`, or the builtin `word` when `path` is
  empty, or `string`. -/
  aliasIsCanonical (d : ProgramDeclaration) (path : List String) : Bool :=
    match d.source.value with
    | .typeAlias a =>
      match resolveProgramTypeAliasBody environment d a.value.value with
      | .ok type =>
        match head type with
        | .constructor (.builtin .word) => name == .word
        | .constructor (.builtin .string) => name == .string
        | .constructor (.declaration id) =>
          match environment.declaration? id with
          | some target => !path.isEmpty && isStandard target path .enum name.text
          | none => false
        | _ => false
      | .error _ => false
    | _ => false

/-- What a name resolves to in the contract's module, `RunContract.exec` through its trait. -/
def resolveName (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) (inContract : Bool) (name : Name)
    (scope : Option ContractScope := none) : Option Resolution :=
  match name with
  | .exec =>
    match resolve environment module contract inContract false "RunContract" (scope := scope) with
    | some (.declaration trait) =>
      match trait.source.value with
      | .trait t => if t.value.methods.any (·.value.signature.name.value == "exec")
          then some (.method trait) else none
      | _ => none
    | _ => none
  | _ => resolve environment module contract inContract name.isValue name.text name.isCallee scope

/-- The definition a name resolves to when it is not std's, at its name. A contract's alias is std's
when its body is in the contract's scope or in the module's: the contract's environment lists its
own types among the module's, where they hide a module alias's body of the same name (`type Same =
NonPayable;` read beside the contract's own `NonPayable`). -/
def wrongBinding? (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) (inContract : Bool) (name : Name)
    (scope : Option ContractScope := none) : Option SourceSpan :=
  match resolveName environment module contract inContract name scope with
  | none => none
  | some resolution =>
    if isCanonical environment name resolution ||
        scope.any (fun s => isCanonical s.environment name resolution) then none
    else match resolution with
      | .declaration d | .constructor d _ | .method d => some (nameSpan d)
      | .contractName span => some span
      | .builtin => none

/-- One name the generated code of a member needs, at the member: `inContract` when the code is
in the contract, where its fields and type parameters are in scope. -/
structure Use where
  span : SourceSpan
  name : Name
  inContract : Bool := true

/-- A parameter's written type. -/
def parameterType (parameter : FunctionParameter) : Option TypeExpr :=
  match parameter.value with
  | .typed _ _ type => some type
  | .error => none

/-- Whether a written type is a tuple. -/
def isTuple (type : TypeExpr) : Bool :=
  match type.value with
  | .tuple (_ :: _ :: _) => true
  | _ => false

/-- Whether a written type mentions an array. A type nested deeper than `fuel` gives `false`. -/
def mentionsArray : Nat → TypeExprValue → Bool
  | 0, _ => false
  | _ + 1, .array _ _ => true
  | fuel + 1, .named name arguments =>
    name.value.components.toList.getLast?.any (·.value == "array") ||
      ((arguments.map fun a => a.elements.toList.any (mentionsArray fuel ·.value)).getD false)
  | fuel + 1, .tuple elements => elements.any (mentionsArray fuel ·.value)
  | fuel + 1, .mapping _ _ key value =>
    mentionsArray fuel key.value || mentionsArray fuel value.value
  | fuel + 1, .proxy _ inner | fuel + 1, .comptime _ _ inner => mentionsArray fuel inner.value
  | fuel + 1, .function _ parameters returns =>
    parameters.elements.any (mentionsArray fuel ·.value) ||
      (returns.map fun r => r.elements.any (mentionsArray fuel ·.value)).getD false
  | _ + 1, .error => false

/-- Whether a type has std's `array` or `DynArray` in it, or bracket syntax not yet lowered to them,
which its selector signature spells `[]`: in a type argument, a component, or a field of a data
type, each data type walked once.
A data type is walked whether or not it has derived ABI evidence; upstream computes no selector
signature for one without it and refuses it by `SC0231`. A type nested deeper than `fuel` gives
`false`. -/
def hasArray (environment : ProgramEnvironment) :
    Nat → List Resolved.DeclarationId → TypeSystem.Ty → Bool
  | 0, _, _ => false
  | fuel + 1, seen, type => match type with
    | .constructor (.builtin .memoryArray) => true
    | .constructor (.declaration id) =>
      match environment.declaration? id with
      | none => false
      | some d =>
        if isStandard d ["std"] .enum "array" || isStandard d ["std"] .enum "DynArray" then true
        else if seen.contains id then false
        else (DataRecursion.dataTypesOf environment [d]).any fun data =>
          data.fields.any fun (_, field) => hasArray environment fuel (id :: seen) field
    | .application function argument =>
      hasArray environment fuel seen function || hasArray environment fuel seen argument
    | .product first second | .function first second =>
      hasArray environment fuel seen first || hasArray environment fuel seen second
    | .comptime inner => hasArray environment fuel seen inner
    | _ => false

/-- Whether a public function's written parameter or result type needs `MethodElement`: it is
written with an array, or it resolves in the contract's scope to a type with one. -/
def needsElement (scope : Option ContractScope) (type : TypeExpr) : Bool :=
  mentionsArray 256 type.value || match scope with
    | some l =>
      match resolveProgramTypeExpr l.environment l.scope type with
      | .ok resolved => hasArray l.environment 256 [] resolved
      | .error _ => false
    | none => false

/-- The names each member's generated code needs, as upstream's check lists them: a constructor
with parameters needs the decoder's names, and `ABITuple` when a parameter is written as a tuple;
when the contract has no function `main`, each public function needs its selector's names, and
`TupleValue` when a parameter or its result is written as a tuple, and `MethodElement` when one
has an array, as written or through an alias or a data type's field in `scope` (`needsElement`);
then each dispatch entry (the public functions and the fallback, or the contract's name when there
is none) needs the dispatcher's names. -/
def uses (contract : ContractDecl) (scope : Option ContractScope := none) :
    List Use := Id.run do
  let members := contract.value.members
  let functions := members.filterMap fun m => match m.value with
    | .function f => some f
    | _ => none
  let constructors := members.filterMap fun m => match m.value with
    | .constructor c => some c
    | _ => none
  let fallbacks := members.filterMap fun m => match m.value with
    | .fallback f => some f
    | _ => none
  let generated := !functions.any (·.value.signature.name.value == "main")
  let mut found : List Use := []
  if constructors.length == 1 then
    for c in constructors do
      let parameters := c.value.parameters.elements
      unless parameters.isEmpty do
        for name in [Name.word, .proxy, .memory, .bytes, .memoryWordReader, .decode] do
          found := found ++ [{ span := c.span, name := name }]
        if parameters.any (fun p => (parameterType p).any isTuple) then
          found := found ++ [{ span := c.span, name := .abiTuple }]
  let mut sites : List (SourceSpan × Bool) := []
  if generated then
    for f in functions do
      let signature := f.value.signature
      if signature.modifiers.publicMarker.isSome && signature.name.value != "fallback" then
        let span := signature.name.span
        for name in [Name.sigString, .string, .methodFields] do
          found := found ++ [{ span := span, name := name, inContract := false }]
        let written := signature.parameters.elements.filterMap parameterType ++
          ((signature.returnsClause.map (·.types.elements)).getD [])
        if written.any (needsElement scope) then
          found := found ++ [{ span := span, name := .methodElement, inContract := false }]
        found := found ++ [{ span := span, name := .method }]
        if written.any isTuple then
          found := found ++ [{ span := span, name := .tupleValue }]
        sites := sites ++ [(span, signature.modifiers.payableMarker.isSome)]
    for f in fallbacks do
      sites := sites ++ [(f.span, f.value.payableMarker.isSome)]
    if sites.isEmpty then
      sites := [(contract.value.name.span, false)]
    for (span, payable) in sites do
      for name in [Name.contract, .fallback, .runContract, .exec,
          if payable then .payable else .nonPayable] do
        found := found ++ [{ span := span, name := name }]
      if fallbacks.isEmpty then
        found := found ++ [{ span := span, name := .defaultFallback }]
        if payable then found := found ++ [{ span := span, name := .nonPayable }]
  return found

/-- `SC0239` for one contract of the module `module`: each name its members' generated code needs
that resolves to another definition, at the member, with the definition as the related span. The
type `Proxy` is checked with the value `Proxy`, and `memory` with the value `memory`. -/
def check (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) : List Diagnostic :=
  let scope := contractScope environment module contract
  (uses contract scope).filterMap fun use =>
    let also := match use.name with
      | .proxy => some Name.proxyValue
      | .memory => some Name.memoryValue
      | _ => none
    let wrong := (wrongBinding? environment module contract use.inContract use.name scope).orElse
      fun _ => also.bind fun n => wrongBinding? environment module contract use.inContract n scope
    wrong.map fun other =>
      { code := "SC0239", span := use.span, related := some other,
        message := s!"generated contract code resolves `{use.name.text}` to a different definition" }

/-- The kind of definition a spelling of the generated code asks for. -/
inductive Wanted where
  | value | type | trait
  deriving BEq

/-- A spelling of the generated code at the place upstream's resolution of that code reports it
when it names nothing. -/
structure Spelling where
  span : SourceSpan
  text : String
  wanted : Wanted
  inContract : Bool := true
  deriving BEq

/-- The spellings of a contract's generated code, each once at its place, as upstream's
resolution of that code reports them when they name nothing:
- a single constructor with parameters spells the decoder's names at the constructor;
- when the contract has no function `main`, each public function, except one named `fallback`,
  spells its selector's names at the function: its payability's type, `Proxy`, `string`, the
  trait `SigString`, and `TupleValue` as a value and a type when a parameter or its result is
  written as a tuple;
- the dispatcher spells its names at the contract's name: `Contract`, `Fallback`, `Method` when
  there is such a public function, `Proxy` as a value and a type, `RunContract`, the fallback's
  payability, `NonPayable` and `fallback_default_implementation` when there is no fallback.
`MethodFields` and `MethodElement` are not among them: upstream does not report them. -/
def spellings (contract : ContractDecl) : List Spelling := Id.run do
  let members := contract.value.members
  let functions := members.filterMap fun m => match m.value with
    | .function f => some f
    | _ => none
  let constructors := members.filterMap fun m => match m.value with
    | .constructor c => some c
    | _ => none
  let fallback := members.findSome? fun m => match m.value with
    | .fallback f => some f
    | _ => none
  let mut found : List Spelling := []
  let add := fun (found : List Spelling) (s : Spelling) =>
    if found.contains s then found else found ++ [s]
  if let [c] := constructors then
    let parameters := c.value.parameters.elements
    unless parameters.isEmpty do
      for (text, wanted) in [("Proxy", Wanted.value), ("abi_decode", .value), ("memory", .value),
          ("MemoryWordReader", .type), ("Proxy", .type), ("bytes", .type), ("memory", .type)] do
        found := add found { span := c.span, text, wanted }
      if parameters.any (fun p => (parameterType p).any isTuple) then
        found := add found { span := c.span, text := "ABITuple", wanted := .type }
  if functions.any (·.value.signature.name.value == "main") then return found
  let entries := functions.filter fun f =>
    f.value.signature.modifiers.publicMarker.isSome && f.value.signature.name.value != "fallback"
  for f in entries do
    let signature := f.value.signature
    let payability := if signature.modifiers.payableMarker.isSome then "Payable" else "NonPayable"
    found := add found { span := f.span, text := payability, wanted := .type }
    for (text, wanted) in [("Proxy", Wanted.type), ("string", .type), ("SigString", .trait)] do
      found := add found { span := f.span, text, wanted, inContract := false }
    let written := signature.parameters.elements.filterMap parameterType ++
      ((signature.returnsClause.map (·.types.elements)).getD [])
    if written.any isTuple then
      for wanted in [Wanted.value, .type] do
        found := add found { span := f.span, text := "TupleValue", wanted }
  let span := contract.value.name.span
  let dispatcher := [("Contract", Wanted.value), ("Fallback", .value)] ++
    (if entries.isEmpty then [] else [("Method", .value)]) ++
    [("Proxy", .value), ("RunContract", .value), ("Proxy", .type),
      (if fallback.any (·.value.payableMarker.isSome) then "Payable" else "NonPayable", .type)] ++
    (if fallback.isNone then [("fallback_default_implementation", .value)] else [])
  for (text, wanted) in dispatcher do
    found := add found { span, text, wanted }
  return found

/-- Whether a spelling names anything in the contract's module, at any place `resolve` looks:
`resolve` gives none both for nothing and for more than one definition at a place. A value may be
a trait, which the generated code qualifies a method with (`RunContract`). `string` is a builtin
type in the compiler profile and std's in the full-source profile, as upstream's. -/
def names (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) (spelling : Spelling) (scope : Option ContractScope) : Bool :=
  let name := spelling.text
  let own := fun (kind : Own) =>
    spelling.inContract && (contractNames contract kind).any (·.1 == name)
  let imported := match buildProgramImports environment module with
    | .ok visibility => some visibility
    | .error _ => none
  match spelling.wanted with
  | .value =>
    own .function || own .constructor || own .field ||
      !(environment.localValuesNamed module name).isEmpty ||
      !(constructorsNamed (environment.declarationsIn module) name).isEmpty ||
      !(environment.localTraitsNamed module name).isEmpty ||
      imported.any fun v => !(v.valuesNamed name).isEmpty || !(v.traitsNamed name).isEmpty ||
        !(constructorsNamed ((v.types.filter (·.constructors.contains name)).map (·.declaration))
          name).isEmpty
  | .type | .trait =>
    own .type ||
      (spelling.inContract && scope.any fun l =>
        l.added.any fun d => d.kind == .typeAlias && d.name == some name) ||
      !(environment.localTypesNamed module name).isEmpty ||
      !(environment.localTraitsNamed module name).isEmpty ||
      imported.any (fun v => !(v.typesNamed name).isEmpty || !(v.traitsNamed name).isEmpty) ||
      name == "word" || (name == "string" && environment.profile == .compiler)

/-- The spellings of a contract's generated code that name nothing in its module, with upstream's
codes: `SC0101` for a value, `SC0103` for a type, `SC0105` for a trait. -/
def undefinedNames (environment : ProgramEnvironment) (module : Workspace.ModuleId)
    (contract : ContractDecl) : List Diagnostic :=
  let scope := contractScope environment module contract
  (spellings contract).filterMap fun s =>
    if names environment module contract s scope then none
    else some <| match s.wanted with
      | .value => ⟨"SC0101", s.span, s!"undefined name: {s.text}", none, []⟩
      | .type => ⟨"SC0103", s.span, s!"undefined type constructor: {s.text}", none, []⟩
      | .trait => ⟨"SC0105", s.span, s!"undefined trait: {s.text}", none, []⟩

/-- `SC0239` for every contract of the program's modules. -/
def program (environment : ProgramEnvironment) : List Diagnostic :=
  environment.declarations.flatMap fun d =>
    match d.source.value with
    | .contract c => check environment d.id.moduleId c
    | _ => []

end Solcore.Frontend.SourceChecks.GeneratedNames
