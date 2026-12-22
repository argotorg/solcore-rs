import Solcore.Prove.Load.Basic

/-!
# Loading SAIL documents: names, types and the catalog

The names of a document and what each stands for (`Catalog`), the reading of types, predicates
and evidence, and the reading of each definition's signature: `readData`, `readTrait`,
`readImplementation`, `readSupers`, `readFunctionSignature`.

The semantics takes nothing out of evidence, so a list of assumptions is closed: the written
list, then the superclasses it implies and does not hold (`Catalog.close`). An impl's
assumptions are its closed list and then its head's superclasses, and evidence by an impl has
a premise for each (`readEvidence`).

A recursive reader takes fuel, the greatest nesting it follows, in place of a termination
argument over `Lean.Json`; the caller gives more than any document nests.

`comptime` is erased from every type and kept as the flags the frontend keeps: a parameter's
`comptime` and a result's `returnComptime`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)
open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem

/-! ## Names -/

/-- The kinds of definition a document names. -/
inductive Kind where
  | data
  | trait
  | implementation
  | function
  | method
  | contract
  deriving Repr, BEq, DecidableEq, Inhabited

def Kind.word : Kind → String
  | .data => "adt"
  | .trait => "trait"
  | .implementation => "impl"
  | .function => "function"
  | .method => "method"
  | .contract => "contract"

/-- A definition without an entry in the catalog, or a body that is not loaded. -/
structure LeftOut where
  name : String
  /-- What is left out: a definition's signature (`adt`, `trait`, `impl`, `function`,
  `method`) or a `body`. -/
  what : String
  reason : String
  deriving Repr, Inhabited

/-- The reason a function that the compiler gives its meaning by name, and that has no body
in the document, is left out. -/
def intrinsicReason : String := "an intrinsic of the compiler, without a body"

/-- The reason a body that uses such a function is left out. -/
def intrinsicUseReason : String := "a use of an intrinsic of the compiler that has no body"

/-- The loader's name of a function that has an adt's or a trait's name: the document's name
with `.function` after it, as an impl's method is named after its impl. A function is apart from
the types and traits in the language and in the document, which gives each reference its kind
(a data type and a trait share one namespace, so one module has at most one of a name); the
loader's names and the Lean constants are one namespace, and `function`, a keyword, names no
definition. `std:unsigned.uint8`'s function is `std:unsigned.uint8.function`, its constants
under `Sol.Std.unsigned.uint8.function`; an interface `I` of the module `m` is a trait and a
function that makes its handles, `main:m.I` and `main:m.I.function`. -/
def sharedFunctionName (name : String) : String := name ++ ".function"

/-- What the names of a library and of the library under it stand for. -/
structure Catalog where
  /-- Every definition with an identity of its own: adts, traits, impls, functions that are
  no impl's method, contracts. -/
  ids : Std.HashMap String (Kind × Resolved.DeclarationId) := {}
  /-- An impl's method's function: its impl's name and its position among the methods. -/
  methodOf : Std.HashMap String (String × Nat) := {}
  dataTypes : Std.HashMap String ProgramDataSignature := {}
  traits : Std.HashMap String ProgramTraitSignature := {}
  implementations : Std.HashMap String ProgramImplementationSignature := {}
  functions : Std.HashMap String ProgramFunctionSignature := {}
  /-- The traits with a superclass: enough to close a list of assumptions. -/
  superTraits : List ProgramTraitSignature := []
  /-- For each impl whose `supers` are read: the evidence of its trait's superclasses at its
  head, under the impl's own assumptions. -/
  supers : Std.HashMap String (List TypedTraitResolution.Evidence) := {}
  /-- The names of the fields of an adt's first constructor, where the document has them. -/
  fieldNames : Std.HashMap String (List String) := {}
  /-- The functions without a body that the compiler gives their meaning by name. -/
  intrinsics : List String := []
  /-- The functions that have an adt's or a trait's name, by the document's name: each is under
  `sharedFunctionName` in the loader's maps. -/
  sharedNames : List String := []
  /-- The definitions without a signature, each with the reason. -/
  leftOut : Std.HashMap String String := {}
  /-- The modules of the library being read, each as its path with dots. -/
  modules : List String := []
  deriving Inhabited

namespace Catalog

/-- The loader's name of the definition of kind `kind` that the document names `name`. -/
def key (catalog : Catalog) (kind : Kind) (name : String) : String :=
  if kind == .function && catalog.sharedNames.contains name then sharedFunctionName name
  else name

/-- The identity of the definition `name`, which must be of kind `kind` and have a
signature. -/
def id (catalog : Catalog) (kind : Kind) (name : String) : D Resolved.DeclarationId :=
  let name := catalog.key kind name
  match catalog.ids[name]? with
  | none => bad s!"no definition is named {name}"
  | some (found, id) =>
      if found != kind then
        bad s!"{name} is named as {kind.word} and is {found.word}"
      else if catalog.leftOut.contains name then
        refuse s!"a use of {name}, which is left out"
      else
        pure id

def dataType (catalog : Catalog) (name : String) : D ProgramDataSignature := do
  let _ ← catalog.id .data name
  match catalog.dataTypes[name]? with
  | some signature => pure signature
  | none => bad s!"the adt {name} is used before it is read"

def trait (catalog : Catalog) (name : String) : D ProgramTraitSignature := do
  let _ ← catalog.id .trait name
  match catalog.traits[name]? with
  | some signature => pure signature
  | none => bad s!"the trait {name} is used before it is read"

/-- The ordinary prelude declaration used for a trait that SAIL names as a builtin. -/
def preludeTraitId (catalog : Catalog) (builtin : String) : D Resolved.DeclarationId := do
  let name := preludeName ++ ":" ++ builtin
  unless catalog.ids.contains name do
    refuse s!"the builtin trait {builtin}, with no prelude under the library"
  let id ← catalog.id .trait name
  unless id.moduleId = externalModule preludeName rfl do bad s!"{name} must belong to the prelude"
  return id

def implementation (catalog : Catalog) (name : String) :
    D ProgramImplementationSignature := do
  let _ ← catalog.id .implementation name
  match catalog.implementations[name]? with
  | some signature => pure signature
  | none => bad s!"the impl {name} is used before it is read"

/-- The signature of a function that is no impl's method, for a use of it. -/
def function (catalog : Catalog) (name : String) : D ProgramFunctionSignature := do
  if catalog.methodOf.contains name then
    refuse "an impl's method named as a function"
  if catalog.intrinsics.contains name then
    refuse intrinsicUseReason
  let _ ← catalog.id .function name
  match catalog.functions[catalog.key .function name]? with
  | some signature => pure signature
  | none => bad s!"the function {name} is used before it is read"

/-- The superclasses of a predicate: its trait's, at the predicate's types. -/
def superclasses (catalog : Catalog) (predicate : ProgramPredicate) : List ProgramPredicate :=
  superclassPredicatesIn catalog.superTraits predicate

/-- A list of assumptions closed: the list, then the superclasses it implies and does not
hold, in the order they are first reached. -/
def close (catalog : Catalog) (predicates : List ProgramPredicate) : List ProgramPredicate :=
  superclassClosure catalog.superTraits predicates

/-- Evidence of superclass `index` of what `evidence` proves: the assumption of it when
`evidence` is an assumption, and for an impl the premise at that place among its last ones,
which prove its head's superclasses. -/
def superEvidence (catalog : Catalog) (evidence : TypedTraitResolution.Evidence) (index : Nat) :
    D (ProgramPredicate × TypedTraitResolution.Evidence) := do
  let supers := catalog.superclasses evidence.goal
  let some predicate := supers[index]?
    | bad s!"superclass {index} is taken of evidence whose trait has {supers.length}"
  match evidence with
  | .byAssumption _ => pure (predicate, .byAssumption predicate)
  | .byImpl _ _ premises =>
      match premises[premises.length - supers.length + index]? with
      | some premise =>
          unless premise.goal = predicate do
            bad "evidence by an impl does not end with its head's superclasses"
          pure (predicate, premise)
      | none => bad "evidence by an impl does not end with its head's superclasses"

/-- Evidence of each predicate of the closed list `closed`, from the evidence of the written
ones, which come first: an added predicate is a superclass of an earlier one, and its
evidence is taken from that one's. `closed` may be at type parameters that the evidence has
replaced: a superclass has the same place in both. -/
def closeEvidence (catalog : Catalog) (closed : List ProgramPredicate)
    (written : List TypedTraitResolution.Evidence) :
    D (List TypedTraitResolution.Evidence) := do
  let mut evidence := written.toArray
  for added in closed.drop written.length do
    let mut found : Option TypedTraitResolution.Evidence := none
    for position in [0:evidence.size] do
      if found.isSome then
        break
      let some earlier := closed[position]? | continue
      let some index := (catalog.superclasses earlier).idxOf? added | continue
      let some source := evidence[position]? | continue
      found := some (← catalog.superEvidence source index).2
    match found with
    | some one => evidence := evidence.push one
    | none => bad "a closed list of assumptions has one that is no superclass of an earlier one"
  pure evidence.toList

end Catalog

/-- A definition's name without its library and its module: `std:std.lidx` is `lidx`, and
`std:unchecked.signed.f` is `f` when `unchecked.signed` is one of the `modules`. The longest
module that begins the name is the definition's; when none does, the module is the name's
first part. -/
def itemName (modules : List String) (name : String) : String :=
  let path := match name.splitOn ":" with
    | _ :: rest@(_ :: _) => ":".intercalate rest
    | _ => name
  let within := modules.filter fun module => path.startsWith (module ++ ".")
  match within.foldl (fun longest module => max longest module.length) 0 with
  | 0 =>
      match path.splitOn "." with
      | _ :: rest@(_ :: _) => ".".intercalate rest
      | _ => path
  | length => (path.drop (length + 1)).toString

/-! ## Types and predicates -/

/-- What `{var: i}` stands for where a type is read. -/
abbrev Variables := Nat → D Ty

/-- The type parameters of a definition, in the document's order. -/
def parametersOf (owner : Resolved.DeclarationId) (count : Nat) : List TypeParameterId :=
  (List.range count).map fun index => ⟨owner, index⟩

/-- `{var: i}` as the `i`-th type parameter of `owner`, which has `count`. -/
def variablesOf (owner : Resolved.DeclarationId) (count : Nat) : Variables := fun index =>
  if index < count then
    pure (.parameter ⟨owner, index⟩)
  else
    bad s!"type parameter {index} is used where {count} are in scope"

/-- Whether a type is written under the `comptime` marker. -/
def isComptime (json : Json) : Bool := (field? json "comptime").isSome

/-- Std keeps a declaration number for its opaque string ADT. Its uses have the
builtin source type, including inside nominal applications and function signatures. -/
def stringType? (name : String) (id : Resolved.DeclarationId) (arguments : List Ty) :
    D (Option Ty) := do
  if name = stdStringName ∧ id.moduleId.library = .standard then
    unless arguments.isEmpty do bad s!"{name} takes no type arguments"
    return some Ty.string
  return none

/-- A type. The marker `comptime` is erased. -/
def readType (catalog : Catalog) (variables : Variables) : Nat → Json → D Ty
  | 0, _ => bad "a type is nested too deep"
  | fuel + 1, json => do
      if let some index := field? json "var" then
        variables (← ofJson index.getNat?)
      else if let some builtin := field? json "builtin" then
        match ← ofJson builtin.getStr? with
        | "word" => pure Ty.word
        | "unit" => pure Ty.unit
        | "bool" => pure Ty.bool
        | "integer" => pure Ty.integer
        | "string" => pure Ty.string
        | other => bad s!"no builtin type is named {other}"
      else if let some pair := field? json "pair" then
        match ← ofJson pair.getArr? with
        | #[left, right] =>
            return .product (← readType catalog variables fuel left)
              (← readType catalog variables fuel right)
        | _ => bad "a pair type has two types"
      else if let some sum := field? json "sum" then
        let some (_, id) := catalog.ids[sumName]?
          | refuse "a sum type, with no prelude under the library"
        match ← ofJson sum.getArr? with
        | #[left, right] =>
            return Ty.nominal id [← readType catalog variables fuel left,
              ← readType catalog variables fuel right]
        | _ => bad "a sum type has two types"
      else if let some name := field? json "adt" then
        let name ← ofJson name.getStr?
        let id ← catalog.id .data name
        let arguments ← (← listField json "args").mapM fun argument =>
          readType catalog variables fuel argument
        pure ((← stringType? name id arguments).getD (Ty.nominal id arguments))
      else if let some function := field? json "fn" then
        let parameters ← (← listField function "params").mapM fun parameter =>
          readType catalog variables fuel parameter
        let result ← readType catalog variables fuel (← field function "ret")
        pure (.function (Ty.productMany parameters) result)
      else if let some inner := field? json "comptime" then
        readType catalog variables fuel inner
      else
        bad s!"not a type: {json.compress}"

/-- A predicate `{trait, main, args}`. -/
def readPredicate (catalog : Catalog) (variables : Variables) (fuel : Nat) (json : Json) :
    D ProgramPredicate := do
  let traitJson ← field json "trait"
  let trait : ProgramTraitId ←
    match traitJson.getStr? with
    | .ok name => do pure (.declaration (← catalog.id .trait name))
    | .error _ =>
        match ← stringField traitJson "builtin" with
        | "Int" => pure (.builtin .int)
        | "Str" => pure (.declaration (← catalog.preludeTraitId "Str"))
        | "invokable" => pure (.declaration (← catalog.preludeTraitId "invokable"))
        | other => refuse s!"the builtin trait {other}"
  let subject ← readType catalog variables fuel (← field json "main")
  let arguments ← (← listField json "args").mapM fun argument =>
    readType catalog variables fuel argument
  if let some (_, id) := catalog.ids[strName]? then
    if trait == .declaration id && !arguments.isEmpty then
      bad "a Str predicate takes no arguments after its subject"
  pure { trait, subject, arguments }

def readPredicates (catalog : Catalog) (variables : Variables) (fuel : Nat)
    (jsons : List Json) : D (List ProgramPredicate) :=
  jsons.mapM fun json => readPredicate catalog variables fuel json

/-- A written list of assumptions. An assumption is found by its predicate, so a list that
has one predicate twice is refused. -/
def readAssumptions (catalog : Catalog) (variables : Variables) (fuel : Nat)
    (jsons : List Json) : D (List ProgramPredicate) := do
  let predicates ← readPredicates catalog variables fuel jsons
  unless predicates.Nodup do
    refuse "an assumption written twice"
  pure predicates

/-! ## Evidence -/

/-- The reason evidence by an impl is not read while that impl's `supers` are not. -/
def supersPending : String := "evidence by an impl whose superclass evidence is not read yet"

/-- Evidence written under an impl's own assumptions, at one use of the impl: the impl's type
parameters replaced by `substitution`, and each assumption by the use's evidence of it.
`closed` are the impl's assumptions and `supplied` the use's evidence of each. -/
def instantiateEvidence (substitution : ParameterSubstitution) (closed : List ProgramPredicate)
    (supplied : List TypedTraitResolution.Evidence) :
    Nat → TypedTraitResolution.Evidence → D TypedTraitResolution.Evidence
  | 0, _ => bad "evidence is nested too deep"
  | _ + 1, .byAssumption goal =>
      match (closed.idxOf? goal).bind (supplied[·]?) with
      | some evidence => pure evidence
      | none => bad "an impl's superclass evidence names an assumption the impl does not have"
  | fuel + 1, .byImpl goal implementation premises => do
      pure (.byImpl (ProgramPredicate.applyParameters substitution goal) implementation
        (← premises.mapM (instantiateEvidence substitution closed supplied fuel)))

/-- Evidence for an impl's assumption or for a goal: the goal it proves and the proof.
`assumptions` are the written assumptions in scope, which `{given: i}` names by position.

Evidence by an impl has a premise for each of the impl's assumptions: the written ones from
`sub`, the superclasses the closed list adds from the evidence of the ones they are
superclasses of, and the head's superclasses from the impl's `supers` at this use. `super`
is the assumption itself when it is taken of an assumption, and the impl's premise at that
place when it is taken of evidence by an impl. -/
def readEvidence (catalog : Catalog) (variables : Variables)
    (assumptions : Array ProgramPredicate) :
    Nat → Json → D (ProgramPredicate × TypedTraitResolution.Evidence)
  | 0, _ => bad "evidence is nested too deep"
  | fuel + 1, json => do
      if let some index := field? json "given" then
        let index ← ofJson index.getNat?
        match assumptions[index]? with
        | some predicate => pure (predicate, .byAssumption predicate)
        | none => bad s!"assumption {index} is used where {assumptions.size} are in scope"
      else if let some name := field? json "impl" then
        let name ← ofJson name.getStr?
        let implementation ← catalog.implementation name
        let some supers := catalog.supers[name]?
          | refuse supersPending
        let arguments ← (← listField json "tyArgs").mapM fun argument =>
          readType catalog variables fuel argument
        unless arguments.length = implementation.parameters.length do
          bad s!"evidence by {name} has {arguments.length} type arguments"
        let substitution : ParameterSubstitution := implementation.parameters.zip arguments
        let goal := ProgramPredicate.applyParameters substitution implementation.head
        let written ← (← listField json "sub").mapM fun premise =>
          readEvidence catalog variables assumptions fuel premise
        let expected := implementation.declaredWherePredicates.map
          (ProgramPredicate.applyParameters substitution)
        unless written.map (·.1) = expected do
          bad s!"evidence by {name} does not prove that impl's assumptions in order"
        let closed := implementation.wherePredicates.take
          (implementation.wherePredicates.length - supers.length)
        let premises ← catalog.closeEvidence closed (written.map (·.2))
        let ofHead ← supers.mapM (instantiateEvidence substitution closed premises fuel)
        unless (premises ++ ofHead).map (·.goal) = implementation.wherePredicates.map
            (ProgramPredicate.applyParameters substitution) do
          bad s!"evidence by {name} does not get a premise for each assumption of that impl"
        pure (goal, .byImpl goal (.declaration implementation.id) (premises ++ ofHead))
      else if let some stated := field? json "builtin" then
        let predicate ← readPredicate catalog variables fuel stated
        if predicate = ProgramSignatures.builtinIntPredicate Ty.word then
          pure (predicate, .byImpl predicate (.builtin .intWord) [])
        else if predicate = ProgramSignatures.builtinIntPredicate Ty.integer then
          pure (predicate, .byImpl predicate (.builtin .intInteger) [])
        else if predicate.trait = .builtin .int then
          refuse "builtin evidence of Int at a type that is neither word nor integer"
        else if catalog.ids[invokableName]?.any (fun (_, id) => predicate.trait == .declaration id) then
          -- `invokable` at a function type: the prelude's impl of its number of parameters.
          let some function := field? (← field stated "main") "fn"
            | refuse "builtin evidence of invokable at a type that is no function type"
          let parameters ← listField function "params"
          let implementation ← catalog.implementation (invokableImplName parameters.length)
          let arguments ← (parameters ++ [← field function "ret"]).mapM fun argument =>
            readType catalog variables fuel argument
          let goal := ProgramPredicate.applyParameters
            (implementation.parameters.zip arguments) implementation.head
          unless goal = predicate do
            bad "builtin evidence of invokable whose arguments are not the function type's"
          pure (goal, .byImpl goal (.declaration implementation.id) [])
        else if catalog.ids[strName]?.any (fun (_, id) => predicate.trait == .declaration id) then
          refuse "builtin Str evidence outside a string conversion"
        else
          bad "builtin evidence for a trait with no builtin implementation"
      else if let some taken := field? json "super" then
        let (_, evidence) ← readEvidence catalog variables assumptions fuel (← field taken "of")
        catalog.superEvidence evidence (← natField taken "index")
      else if (field? json "derived").isSome then
        refuse "evidence of a derived impl"
      else
        bad s!"not evidence: {json.compress}"

/-- Evidence as a row of a body's ledger holds it: an assumption is named as one. -/
def rowEvidence : TypedTraitResolution.Evidence → PredicateEvidence
  | .byAssumption predicate => .assumption predicate
  | evidence => .implementation evidence

def readRowEvidence (catalog : Catalog) (variables : Variables)
    (assumptions : Array ProgramPredicate) (fuel : Nat) (json : Json) :
    D (ProgramPredicate × PredicateEvidence) := do
  let (goal, evidence) ← readEvidence catalog variables assumptions fuel json
  pure (goal, rowEvidence evidence)

/-! ## Signatures -/

/-- A function's parameters, result and assumptions, read with its type parameters in
scope. -/
structure FunctionHead where
  typeParameters : Nat
  parameters : List ProgramFunctionParameter
  returnType : Ty
  returnComptime : Bool
  predicates : List ProgramPredicate

/-- The head of a function of the document; its type parameters are `owner`'s. -/
def readFunctionHead (catalog : Catalog) (owner : Resolved.DeclarationId) (fuel : Nat)
    (json : Json) : D FunctionHead := do
  let typeParameters := (← arrayField json "typeParams").size
  let variables := variablesOf owner typeParameters
  let parameters ← (← listField json "params").mapM fun parameter => do
    let type ← field parameter "ty"
    let flag := match field? parameter "comptime" with
      | some (.bool true) => true
      | _ => false
    pure ({
      name := ← stringField parameter "name"
      type := ← readType catalog variables fuel type
      comptime := flag || isComptime type } : ProgramFunctionParameter)
  let result ← field json "ret"
  pure {
    typeParameters
    parameters
    returnType := ← readType catalog variables fuel result
    returnComptime := isComptime result
    predicates := ← readAssumptions catalog variables fuel (← listField json "preds") }

/-- The type of a function with these parameters and this result. -/
def functionType (parameters : List ProgramFunctionParameter) (result : Ty) : Ty :=
  .function (Ty.productMany (parameters.map (·.type))) result

def readData (catalog : Catalog) (fuel : Nat) (json : Json) : D ProgramDataSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .data name
  let count := (← arrayField json "typeParams").size
  let ctors ← arrayField json "ctors"
  if name = stdStringName ∧ id.moduleId.library = .standard then
    unless count = 0 ∧ ctors.isEmpty do
      bad s!"{name} must have no type parameters or constructors"
  let variables := variablesOf id count
  let mut constructors : Array ProgramDataConstructorSignature := #[]
  for constructor in ctors do
    let fields ← (← listField constructor "fields").mapM fun type =>
      readType catalog variables fuel type
    constructors := constructors.push {
      id := ⟨id, constructors.size⟩
      name := ← stringField constructor "name"
      payloadTypes := fields
      source := emptyEnumConstructor }
  pure {
    id
    name := itemName catalog.modules name
    parameters := parametersOf id count
    constructors := constructors.toList
    source := emptyEnumDecl }

/-- The names of the fields of an adt's first constructor, when the document has them. -/
def readFieldNames (json : Json) : D (Option (List String)) := do
  match (← listField json "ctors").head? with
  | none => pure none
  | some constructor =>
      match field? constructor "fieldNames" with
      | some (.arr names) => some <$> names.toList.mapM fun name => ofJson name.getStr?
      | _ => pure none

/-- A trait. Its parameters are the head's subject, then the head's arguments, whatever
order the document's `typeParams` has; its superclasses are its `where` predicates. -/
def readTrait (catalog : Catalog) (fuel : Nat) (json : Json) : D ProgramTraitSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .trait name
  let count := (← arrayField json "typeParams").size
  let head ← field json "head"
  let order ← ((← field head "main") :: (← listField head "args")).mapM fun type =>
    match field? type "var" with
    | some index => ofJson index.getNat?
    | none => bad s!"the head of the trait {name} is not made of its type parameters"
  unless order.length = count ∧ (List.range count).all order.contains do
    bad s!"the head of the trait {name} does not name each of its type parameters once"
  let variables : Variables := fun index =>
    match order.idxOf? index with
    | some position => pure (.parameter ⟨id, position⟩)
    | none => bad s!"type parameter {index} is used in the trait {name}, which has {count}"
  let mut methods : Array ProgramTraitMethodSignature := #[]
  for method in ← arrayField json "methods" do
    unless (← arrayField method "typeParams").isEmpty do
      refuse "a trait method with type parameters of its own"
    -- Its own assumptions are at the trait's parameters: a caller proves them, closed.
    let declared ← readAssumptions catalog variables fuel (← listField method "preds")
    let parameters ← (← listField method "params").mapM fun parameter => do
      let type ← field parameter "ty"
      pure ({
        name := ← stringField parameter "name"
        type := ← readType catalog variables fuel type
        comptime := isComptime type } : ProgramFunctionParameter)
    let result ← field method "ret"
    methods := methods.push {
      id := ⟨id, methods.size⟩
      name := ← stringField method "name"
      parameters
      returnTypes := [← readType catalog variables fuel result]
      returnComptime := isComptime result
      wherePredicates := catalog.close declared
      source := emptyTraitMethod
      declaredWherePredicates := declared }
  let names := methods.toList.map (·.name)
  if let some twice := names.find? fun method => names.count method > 1 then
    bad s!"the trait {name} has two methods named {twice}"
  let supers := match field? json "supers" with
    | some (.arr supers) => supers.toList
    | _ => []
  pure {
    id
    name := itemName catalog.modules name
    parameters := parametersOf id count
    wherePredicates := ← readPredicates catalog variables fuel supers
    methods := methods.toList
    source := emptyTraitDecl }

/-- An impl, with the signature of each method from the method's function. `functions` are
the document's functions by name. Its assumptions are its written list closed, then its
head's superclasses; a method's own are the method's written list closed. -/
def readImplementation (catalog : Catalog) (functions : Std.HashMap String Json) (fuel : Nat)
    (json : Json) : D ProgramImplementationSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .implementation name
  let count := (← arrayField json "typeParams").size
  let variables := variablesOf id count
  if let some refused := field? json "refused" then
    let form := (refused.getStr?.toOption).getD refused.compress
    refuse s!"superclass evidence refused by the writer: {form}"
  let predicates ← readAssumptions catalog variables fuel (← listField json "preds")
  let headJson ← field json "head"
  let head ← readPredicate catalog variables fuel headJson
  let trait? ← match head.trait with
    | .builtin _ => pure none
    | .declaration _ => do
        let traitJson ← field headJson "trait"
        let traitName ← match traitJson.getStr? with
          | .ok name => pure name
          | .error _ => pure (preludeName ++ ":" ++ (← stringField traitJson "builtin"))
        pure (some (← catalog.trait traitName))
  let isStr := catalog.ids[strName]?.any fun (_, id) => head.trait == .declaration id
  let declaredMethods ← arrayField json "methods"
  if isStr && declaredMethods.size != 1 then bad s!"{name} must implement Str.fromString"
  let mut methods : Array ProgramImplMethodSignature := #[]
  for method in declaredMethods do
    let methodName ← stringField method "method"
    let functionName ← stringField method "function"
    let some function := functions[functionName]?
      | bad s!"the impl {name} lists {functionName}, which is no function of the document"
    let functionHead ← readFunctionHead catalog id fuel function
    if isStr then
      unless functionHead.parameters.map (·.type) = [Ty.string] ∧
          functionHead.returnType = head.subject ∧ functionHead.predicates = predicates do
        bad s!"{functionName} must implement Str.fromString(string) at its impl's subject"
    unless functionHead.typeParameters = count do
      refuse "an impl method with type parameters of its own"
    unless functionHead.predicates.take predicates.length = predicates do
      bad s!"the method {functionName} does not have its impl's assumptions first"
    let traitMethod : ProgramTraitMethodId ←
      match trait? with
      | none => pure (builtinIntMethodId id)
      | some trait =>
          match trait.methods.find? (·.name = methodName) with
          | some signature => pure signature.id
          | none => bad s!"the trait of the impl {name} has no method {methodName}"
    methods := methods.push {
      id := ⟨id, methods.size⟩
      traitMethod
      name := methodName
      parameters := functionHead.parameters
      returnTypes := [functionHead.returnType]
      returnComptime := functionHead.returnComptime
      wherePredicates := catalog.close (functionHead.predicates.drop predicates.length)
      source := emptyImplMethod
      declaredWherePredicates := functionHead.predicates.drop predicates.length }
  -- The impl gives each of its trait's methods once, and evidence of each superclass.
  if let some trait := trait? then
    let names := methods.toList.map (·.name)
    if let some twice := names.find? fun method => names.count method > 1 then
      bad s!"the impl {name} lists the method {twice} twice"
    if let some missing := trait.methods.find? fun method => !names.contains method.name then
      bad s!"the impl {name} has no method {missing.name} of its trait"
  let stated := match field? json "supers" with
    | some (.arr supers) => supers.size
    | _ => 0
  let expected := (catalog.superclasses head).length
  unless stated = expected do
    bad s!"the impl {name} has {stated} pieces of superclass evidence, and its trait \
      {expected} superclasses"
  pure {
    id
    isDefault := ← boolField json "default"
    parameters := parametersOf id count
    head
    wherePredicates := catalog.close predicates ++ catalog.superclasses head
    declaredWherePredicates := predicates
    methods := methods.toList
    source := emptyImplDecl }

/-- An impl's `supers`: evidence of each of its trait's superclasses at its head, under the
impl's written assumptions. A document without the field has none. -/
def readSupers (catalog : Catalog) (fuel : Nat) (json : Json) :
    D (List TypedTraitResolution.Evidence) := do
  let name ← stringField json "name"
  let implementation ← catalog.implementation name
  let expected := catalog.superclasses implementation.head
  let stated := match field? json "supers" with
    | some (.arr supers) => supers.toList
    | _ => []
  unless stated.length = expected.length do
    bad s!"the impl {name} has {stated.length} pieces of superclass evidence, and its trait \
      {expected.length} superclasses"
  let variables := variablesOf implementation.id implementation.parameters.length
  let assumptions := implementation.declaredWherePredicates.toArray
  (stated.zip expected).mapM fun (evidence, predicate) => do
    let (goal, evidence) ← readEvidence catalog variables assumptions fuel evidence
    unless goal = predicate do
      bad s!"the impl {name} has superclass evidence that is not of its trait's superclass"
    pure evidence

/-- The signature of a function that is no impl's method; its assumptions are its written
list closed. -/
def readFunctionSignature (catalog : Catalog) (fuel : Nat) (json : Json) :
    D ProgramFunctionSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .function name
  let head ← readFunctionHead catalog id fuel json
  pure {
    id
    name := itemName catalog.modules name
    parameters := head.parameters
    returnTypes := [head.returnType]
    returnComptime := head.returnComptime
    scheme := {
      parameters := parametersOf id head.typeParameters
      predicates := catalog.close head.predicates
      body := functionType head.parameters head.returnType }
    declaredPredicates := head.predicates
    source := emptyFunctionDecl }

end Solcore.Prove.Load
