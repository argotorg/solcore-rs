import Solcore.Prove.Load.Basic

/-!
# Loading K documents: names, types and the catalog

The names of a document and what each stands for (`Catalog`), the reading of types, predicates
and evidence, and the reading of each definition's signature: `readData`, `readTrait`,
`readImplementation`, `readFunctionSignature`.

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
  /-- The definitions without a signature, each with the reason. -/
  leftOut : Std.HashMap String String := {}
  /-- The modules of the library being read, each as its path with dots. -/
  modules : List String := []
  deriving Inhabited

namespace Catalog

/-- The identity of the definition `name`, which must be of kind `kind` and have a
signature. -/
def id (catalog : Catalog) (kind : Kind) (name : String) : D Resolved.DeclarationId :=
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

def implementation (catalog : Catalog) (name : String) :
    D ProgramImplementationSignature := do
  let _ ← catalog.id .implementation name
  match catalog.implementations[name]? with
  | some signature => pure signature
  | none => bad s!"the impl {name} is used before it is read"

/-- The signature of a function that is no impl's method. -/
def function (catalog : Catalog) (name : String) : D ProgramFunctionSignature := do
  if catalog.methodOf.contains name then
    refuse "an impl's method named as a function"
  let _ ← catalog.id .function name
  match catalog.functions[name]? with
  | some signature => pure signature
  | none => bad s!"the function {name} is used before it is read"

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
        | "string" => refuse "the builtin string type"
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
        let id ← catalog.id .data (← ofJson name.getStr?)
        let arguments ← (← listField json "args").mapM fun argument =>
          readType catalog variables fuel argument
        pure (Ty.nominal id arguments)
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
        | "invokable" =>
            match catalog.ids[invokableName]? with
            | some (_, id) => pure (.declaration id)
            | none => refuse "the builtin trait invokable, with no prelude under the library"
        | other => refuse s!"the builtin trait {other}"
  let subject ← readType catalog variables fuel (← field json "main")
  let arguments ← (← listField json "args").mapM fun argument =>
    readType catalog variables fuel argument
  pure { trait, subject, arguments }

def readPredicates (catalog : Catalog) (variables : Variables) (fuel : Nat)
    (jsons : List Json) : D (List ProgramPredicate) :=
  jsons.mapM fun json => readPredicate catalog variables fuel json

/-! ## Evidence -/

/-- Evidence for an impl's assumption or for a goal: the goal it proves and the proof.
`assumptions` are the assumptions in scope, which `{given: i}` names by position. -/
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
        let arguments ← (← listField json "tyArgs").mapM fun argument =>
          readType catalog variables fuel argument
        unless arguments.length = implementation.parameters.length do
          bad s!"evidence by {name} has {arguments.length} type arguments"
        let substitution : ParameterSubstitution := implementation.parameters.zip arguments
        let goal := ProgramPredicate.applyParameters substitution implementation.head
        let premises ← (← listField json "sub").mapM fun premise =>
          readEvidence catalog variables assumptions fuel premise
        let expected := implementation.wherePredicates.map
          (ProgramPredicate.applyParameters substitution)
        unless premises.map (·.1) = expected do
          bad s!"evidence by {name} does not prove that impl's assumptions in order"
        pure (goal, .byImpl goal (.declaration implementation.id) (premises.map (·.2)))
      else if let some stated := field? json "builtin" then
        let predicate ← readPredicate catalog variables fuel stated
        if predicate = ProgramSignatures.builtinIntPredicate Ty.word then
          pure (predicate, .byImpl predicate (.builtin .intWord) [])
        else if predicate = ProgramSignatures.builtinIntPredicate Ty.integer then
          pure (predicate, .byImpl predicate (.builtin .intInteger) [])
        else if predicate.trait = .builtin .int then
          refuse "builtin evidence of Int at a type that is neither word nor integer"
        else
          -- `invokable` at a function type: the prelude's impl of its number of parameters.
          let some function := field? (← field stated "main") "fn"
            | refuse "builtin evidence of invokable at a type that is no function type"
          let parameters ← listField function "params"
          if parameters.length > invokableBound then
            refuse s!"invokable at a function of more than {invokableBound} parameters"
          let implementation ← catalog.implementation (invokableImplName parameters.length)
          let arguments ← (parameters ++ [← field function "ret"]).mapM fun argument =>
            readType catalog variables fuel argument
          let goal := ProgramPredicate.applyParameters
            (implementation.parameters.zip arguments) implementation.head
          unless goal = predicate do
            bad "builtin evidence of invokable whose arguments are not the function type's"
          pure (goal, .byImpl goal (.declaration implementation.id) [])
      else if (field? json "super").isSome then
        refuse "evidence taken from a superclass"
      else if (field? json "derived").isSome then
        refuse "evidence of a derived impl"
      else
        bad s!"not evidence: {json.compress}"

/-- Evidence as a row of a body's ledger holds it: an assumption is named as one. -/
def readRowEvidence (catalog : Catalog) (variables : Variables)
    (assumptions : Array ProgramPredicate) (fuel : Nat) (json : Json) :
    D (ProgramPredicate × PredicateEvidence) := do
  let (goal, evidence) ← readEvidence catalog variables assumptions fuel json
  match evidence with
  | .byAssumption predicate => pure (goal, .assumption predicate)
  | evidence => pure (goal, .implementation evidence)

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
    predicates := ← readPredicates catalog variables fuel (← listField json "preds") }

/-- The type of a function with these parameters and this result. -/
def functionType (parameters : List ProgramFunctionParameter) (result : Ty) : Ty :=
  .function (Ty.productMany (parameters.map (·.type))) result

def readData (catalog : Catalog) (fuel : Nat) (json : Json) : D ProgramDataSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .data name
  let count := (← arrayField json "typeParams").size
  let variables := variablesOf id count
  let mut constructors : Array ProgramDataConstructorSignature := #[]
  for constructor in ← arrayField json "ctors" do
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

/-- A trait. Its parameters are the head's subject, then the head's arguments, whatever
order the document's `typeParams` has; its superclasses are not loaded. -/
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
    unless (← arrayField method "typeParams").isEmpty ∧ (← arrayField method "preds").isEmpty do
      refuse "a trait method with type parameters or assumptions of its own"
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
      wherePredicates := []
      source := emptyTraitMethod }
  pure {
    id
    name := itemName catalog.modules name
    parameters := parametersOf id count
    wherePredicates := []
    methods := methods.toList
    source := emptyTraitDecl }

/-- An impl, with the signature of each method from the method's function. `functions` are
the document's functions by name. -/
def readImplementation (catalog : Catalog) (functions : Std.HashMap String Json) (fuel : Nat)
    (json : Json) : D ProgramImplementationSignature := do
  let name ← stringField json "name"
  let id ← catalog.id .implementation name
  let count := (← arrayField json "typeParams").size
  let variables := variablesOf id count
  let predicates ← readPredicates catalog variables fuel (← listField json "preds")
  let headJson ← field json "head"
  let head ← readPredicate catalog variables fuel headJson
  let trait? ← match (← field headJson "trait").getStr? with
    | .ok traitName => do pure (some (← catalog.trait traitName))
    | .error _ => pure none
  let mut methods : Array ProgramImplMethodSignature := #[]
  for method in ← arrayField json "methods" do
    let methodName ← stringField method "method"
    let functionName ← stringField method "function"
    let some function := functions[functionName]?
      | bad s!"the impl {name} lists {functionName}, which is no function of the document"
    let functionHead ← readFunctionHead catalog id fuel function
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
      wherePredicates := functionHead.predicates.drop predicates.length
      source := emptyImplMethod }
  pure {
    id
    isDefault := ← boolField json "default"
    parameters := parametersOf id count
    head
    wherePredicates := predicates
    methods := methods.toList
    source := emptyImplDecl }

/-- The signature of a function that is no impl's method. -/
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
      predicates := head.predicates
      body := functionType head.parameters head.returnType }
    source := emptyFunctionDecl }

end Solcore.Prove.Load
