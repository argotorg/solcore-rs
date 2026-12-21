import Solcore.Prove.Load.Callable
import Solcore.Prove.Load.Contract
import Solcore.Frontend.SourcePrelude.Intrinsics

/-!
# Loading SAIL documents: a library

`readLibrary` reads a whole document into a `Library`: the catalog's entries and the bodies
that load, each under its name in the document, and what is left out with the reason. It is
a plain function to `Except`, so it runs outside the command too.

Identities are numbered once for each library, over its adts, traits, impls, functions that
are no impl's method, and contracts, in the document's order. A definition that is left out
keeps its number.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)
open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem
open Solcore.SourceSemantics

/-- Source provenance for a diagnostic. The writer emits one SAIL statement per outer
source statement, but a generated contract helper has only its owner's source. -/
structure BodyOrigin where
  path : String
  hash : String
  item : String
  generated : Option String
  statementEnds : Array Nat

private def bodyOrigin? (sources : List (String × Json)) (function : Json) (name : String)
    (ends : Array Nat) : Option BodyOrigin := do
  let origin ← field? function "origin"
  let (moduleName, fullName, generated) ← match field? origin "source" with
    | some source => do
      let parts ← (source.getObjValAs? (List String) "module").toOption
      pure (".".intercalate parts, name, none)
    | none => do
      let generated ← field? origin "generated"
      let owner ← (generated.getObjValAs? String "from").toOption
      let kind ← (generated.getObjValAs? String "kind").toOption
      -- The writer's generated owner is a top-level contract in this module.
      let qualified := (owner.splitOn ":").getLastD owner
      pure (".".intercalate (qualified.splitOn ".").dropLast, owner, some kind)
  let file ← sources.lookup moduleName
  return { path := ← (file.getObjValAs? String "path").toOption
           hash := (file.getObjValAs? String "hash").toOption.getD ""
           item := itemName [moduleName] fullName, generated, statementEnds := ends }

/-- A fragment's public entries, in the order of its own catalog and body lists. -/
structure NamedEntries where
  name : String
  hash : String
  module : Workspace.ModuleId
  /-- The name of the library under it, when it has one. -/
  base : Option String
  /-- Every definition of the library with an identity of its own, in the order of the
  numbering, left-out ones among them. -/
  ids : Array (String × Kind × Resolved.DeclarationId)
  dataTypes : Array (String × ProgramDataSignature)
  traits : Array (String × ProgramTraitSignature)
  implementations : Array (String × ProgramImplementationSignature)
  /-- The methods' functions of the impls above: each function's name, its impl's name and
  its position among that impl's methods. -/
  methodFunctions : Array (String × String × Nat)
  contractSignatures : Array (String × ProgramContractSignature) := #[]
  functions : Array (String × ProgramFunctionSignature)
  /-- The loaded bodies of the functions that are no impl's method. -/
  definitions : Array (String × FunctionDefinition)
  /-- The loaded bodies of the impls' methods, each under its function's name. -/
  methods : Array (String × MethodDefinition)
  origins : Std.HashMap String BodyOrigin := {}
  contracts : Array ContractInfo
  leftOut : Array LeftOut

structure LibraryIdentity where
  name : String
  hash : String
  deriving BEq, Repr

def NamedEntries.identity (e : NamedEntries) : LibraryIdentity := ⟨e.name, e.hash⟩

/-- A SAIL reading also retains the resolver tables for its dependent documents. -/
structure Library extends NamedEntries where
  catalog : Catalog
  dependency : Option LibraryIdentity := none
  /-- The labels whose values the reading did not have: their bodies are left out. -/
  labelRequests : Array LabelRequest := #[]
  /-- The labels of the loaded bodies, each under its body's name. -/
  labelUses : Array (String × LabelUse) := #[]
  /-- The expression literals of the loaded bodies read with a constant, by their body's name. -/
  constantUses : Array (String × ConstantUse) := #[]

/-- The nesting a reading follows unless told otherwise; no document comes near it. -/
def defaultFuel : Nat := 100000

/-- Put the definition's name before what is wrong with it. -/
def inDefinition {α : Type} (name : String) (result : D α) : D α :=
  result.mapError fun
    | .bad message => .bad s!"{name}: {message}"
    | .form form => .form form

/-- A compiler string marker belongs to exactly one declaration in the standard library. -/
def recognizedStringIntrinsic? (library name : String) (function : Json) : D (Option StringPrim) := do
  let canonical := library == "std" &&
    (name.dropPrefix? "std:std.").any (fun leaf => (Frontend.SourcePrelude.stringIntrinsic? leaf.toString).isSome)
  let some marker := field? function "intrinsic" | do
    if canonical && (field? function "body").isNone && (field? function "refused").isNone then
      bad s!"{name} has no body or intrinsic marker"
    return none
  let marker ← ofJson marker.getStr?
  if let some op := Frontend.SourcePrelude.stringIntrinsic? marker then
    unless library = "std" ∧ name = "std:std." ++ marker do
      bad s!"intrinsic {marker} belongs to std:std.{marker} in library std"
    return some op
  if canonical then
    bad s!"intrinsic {marker} does not match {name}"
  return none

/-- Check the written parameter flags as well as the signature after type erasure. -/
def validateStringIntrinsicHead (op : StringPrim) (signature : ProgramFunctionSignature)
    (function : Json) : D Unit := do
  unless signature.scheme.parameters.isEmpty ∧ signature.declaredPredicates.isEmpty do
    bad "expected no type parameters or predicates"
  unless signature.parameters.map (·.type) = op.inputs ∧ signature.returnTypes = [op.result] do
    bad s!"expected parameter types {repr op.inputs} and result {repr op.result}"
  let flags ← (← listField function "params").mapM (boolField · "comptime")
  unless flags.all id && !signature.returnComptime do
    bad "expected comptime parameters and an unmarked result"

/-- Inspect only selected builtin invocation evidence. An ordinary function of many
parameters does not by itself demand a dictionary. Descending also finds nested
evidence (for example the callback under a derived dispatch tuple). -/
private def demandArities : Nat → Json → List Nat → List Nat
  | 0, _, arities => arities
  | fuel + 1, json, arities =>
    match json with
    | .arr items => items.foldl (fun acc item => demandArities fuel item acc) arities
    | .obj fields =>
      let arity := do
        let evidence ← fields.get? "builtin"
        let trait ← field? evidence "trait"
        guard (trait == .str invokableName || field? trait "builtin" == some (.str "invokable"))
        let fn ← field? (← field? evidence "main") "fn"
        let args ← (← field? fn "params").getArr?.toOption
        return args.size
      let arities := match arity with
        | some n => if arities.contains n then arities else n :: arities
        | none => arities
      fields.foldl (fun acc _ child => demandArities fuel child acc) arities
    | _ => arities

/-- Check type applications even in annotations the body reader reconstructs, such as a
constructor callee's type. Constructors and projections also name their ADT, but a term's
arguments are expressions or patterns. -/
private def checkDataApplications (arities : Std.HashMap String Nat) : Nat → Json → D Unit
  | 0, _ => bad "a document is nested too deep"
  | fuel + 1, json => do
    match json with
    | .arr items =>
      for item in items do checkDataApplications arities fuel item
    | .obj fields =>
      if let some (.str name) := fields.get? "adt" then
        if (fields.get? "k").isNone then
          if let some expected := arities[name]? then
            let actual := (← listField json "args").length
            unless actual == expected do
              bad s!"the adt {name} takes {expected} type arguments, got {actual}"
      for (_, child) in fields do checkDataApplications arities fuel child
    | _ => pure ()

/-- Read a document. `base` is the library it is loaded on, already read: the one it depends
on, or the prelude for a document that depends on nothing. With none, a document that
depends on nothing is read alone, and what the prelude would give it is left out. -/
def readLibrary (base : Option Library) (json : Json) (fuel : Nat := defaultFuel) (profile : SourceProfile := .compiler)
    (labels : Std.HashMap String (Except String SourceSemantics.Dynamic.Value) := {}) :
    D Library := do
  let format ← stringField json "format"
  unless format = "solcore.sail/1" do
    bad s!"the document's format is {format}, not solcore.sail/1"
  let name ← stringField json "library"
  let hash ← stringField json "hash"
  let module ← moduleOf name
  let depends ← (← listField json "depends").mapM fun dependency => do
    pure (← stringField dependency "library", ← stringField dependency "hash")
  match base, depends with
  | none, [] => pure ()
  | none, (library, _) :: _ => bad s!"it depends on library {library}, which is not loaded"
  | some base, [] =>
      unless base.name = preludeName ∧ name ≠ preludeName do
        bad s!"it depends on no library and is loaded on library {base.name}"
  | some base, [(library, dependencyHash)] =>
      unless library = base.name do
        bad s!"it depends on library {library}, and is loaded on library {base.name}"
      unless dependencyHash = base.hash do
        bad s!"it was written against library {library} of hash {dependencyHash}; \
          the one loaded has hash {base.hash}"
      if base.name = name then
        bad s!"library {name} depends on itself"
  | some base, depends =>
      bad s!"it depends on {depends.length} libraries and is loaded on library \
        {base.name}; only one dependency loads yet"
  let adts ← arrayField json "adts"
  let traits ← arrayField json "traits"
  let impls ← arrayField json "impls"
  let functions ← arrayField json "functions"
  let contracts ← arrayField json "contracts"
  let sourceFiles ← (← listField json "sources").mapM fun source => do
    let segments ← (← listField source "module").mapM fun segment => ofJson segment.getStr?
    pure (".".intercalate segments, source)
  let modules := sourceFiles.map (·.1)
  -- The methods' functions, and every function by name.
  let mut catalog : Catalog := { (base.map (·.catalog)).getD {} with modules }
  let mut functionJson : Std.HashMap String Json := {}
  let mut stringIntrinsics : Std.HashMap String StringPrim := {}
  for function in functions do
    let functionName ← stringField function "name"
    functionJson := functionJson.insert functionName function
    let hasBody := (field? function "body").isSome
    let hasRefusal := (field? function "refused").isSome
    if hasBody && hasRefusal then
      bad s!"{functionName} has both a body and a refusal"
    match ← inDefinition functionName (recognizedStringIntrinsic? name functionName function) with
    | some op =>
        -- A compiler primitive means only what the primitive does: the writer gives it neither.
        if hasBody then
          bad s!"{functionName} is a compiler primitive and has a body"
        if hasRefusal then
          bad s!"{functionName} is a compiler primitive and has a refusal"
        stringIntrinsics := stringIntrinsics.insert functionName op
    | none =>
        if (field? function "body").isNone && (field? function "intrinsic").isSome then
          catalog := { catalog with intrinsics := catalog.intrinsics ++ [functionName] }
  for impl in impls do
    let implName ← stringField impl "name"
    let mut index := 0
    for method in ← arrayField impl "methods" do
      catalog := { catalog with
        methodOf := catalog.methodOf.insert (← stringField method "function") (implName, index) }
      index := index + 1
  -- One numbering over the definitions with an identity of their own.
  let mut ids : Array (String × Kind × Resolved.DeclarationId) := #[]
  for (kind, definitions) in
      [(Kind.data, adts), (.trait, traits), (.implementation, impls), (.function, functions),
        (.contract, contracts)] do
    for definition in definitions do
      let mut definitionName ← stringField definition "name"
      if kind == .function && catalog.methodOf.contains definitionName then
        continue
      -- A function that has an adt's or a trait's name is under a name of its own.
      if kind == .function && (catalog.ids[definitionName]?).any fun (found, _) =>
          found == .data || found == .trait then
        catalog := { catalog with sharedNames := catalog.sharedNames ++ [definitionName] }
        definitionName := sharedFunctionName definitionName
      if catalog.ids.contains definitionName then
        bad s!"two definitions are named {definitionName}"
      let id : Resolved.DeclarationId := ⟨module, ids.size⟩
      catalog := { catalog with ids := catalog.ids.insert definitionName (kind, id) }
      ids := ids.push (definitionName, kind, id)
  -- Collect every arity before reading fields, including forward and recursive references.
  let mut arities : Std.HashMap String Nat := {}
  for (key, signature) in catalog.dataTypes do
    arities := arities.insert key signature.parameters.length
  for adt in adts do
    arities := arities.insert (← stringField adt "name") (← arrayField adt "typeParams").size
  for group in [adts, traits, impls, functions, contracts] do
    for definition in group do
      inDefinition (← stringField definition "name") (checkDataApplications arities fuel definition)
  -- Append generated IDs after all identities allocated by the writer. The inherited
  -- catalog includes every earlier layer, including dictionaries first demanded there.
  let mut dictionaries := #[]
  if let some (.trait, traitId) := catalog.ids[invokableName]? then
    let collect (key : String) (acc : List Nat) (entry : Json) :=
      (field? entry key).map (fun rows => demandArities fuel rows acc) |>.getD acc
    let demands := functions.foldl (collect "body") (impls.foldl (collect "supers") [])
    for n in demands.mergeSort do
      let publicName := invokableImplName n
      unless catalog.implementations.contains publicName || ids.any (·.1 == publicName) do
        let id : Resolved.DeclarationId := ⟨module, ids.size⟩
        let dict := Callable.dictionary traitId id n
        ofJson (validateBody dict.method.body)
        ids := ids.push (publicName, .implementation, id)
        dictionaries := dictionaries.push (publicName, dict)
        catalog := { catalog with
          ids := catalog.ids.insert publicName (.implementation, id)
          implementations := catalog.implementations.insert publicName dict.signature
          methodOf := catalog.methodOf.insert (publicName ++ ".invoke") (publicName, 0)
          supers := catalog.supers.insert publicName [] }
  let mut leftOut : Array LeftOut := #[]
  -- Adts: one left out takes with it each adt that names it.
  let mut dataTypes : Array (String × ProgramDataSignature) := #[]
  for _ in [0:adts.size + 1] do
    let mut changed := false
    dataTypes := #[]
    for adt in adts do
      let adtName ← stringField adt "name"
      if catalog.leftOut.contains adtName then
        continue
      match inDefinition adtName (readData catalog fuel adt) with
      | .ok signature =>
          catalog := { catalog with dataTypes := catalog.dataTypes.insert adtName signature }
          if let some names ← readFieldNames adt then
            catalog := { catalog with fieldNames := catalog.fieldNames.insert adtName names }
          dataTypes := dataTypes.push (adtName, signature)
      | .error (.form reason) =>
          catalog := { catalog with
            leftOut := catalog.leftOut.insert adtName reason
            dataTypes := catalog.dataTypes.erase adtName }
          leftOut := leftOut.push { name := adtName, what := Kind.data.word, reason }
          changed := true
      | .error error => throw error
    unless changed do
      break
  -- Traits.
  let mut traitSignatures : Array (String × ProgramTraitSignature) := #[]
  for trait in traits do
    let traitName ← stringField trait "name"
    match inDefinition traitName (readTrait catalog fuel trait) with
    | .ok signature =>
        catalog := { catalog with
          traits := catalog.traits.insert traitName signature
          superTraits :=
            if signature.wherePredicates.isEmpty then catalog.superTraits
            else catalog.superTraits ++ [signature] }
        traitSignatures := traitSignatures.push (traitName, signature)
    | .error (.form reason) =>
        catalog := { catalog with leftOut := catalog.leftOut.insert traitName reason }
        leftOut := leftOut.push { name := traitName, what := Kind.trait.word, reason }
    | .error error => throw error
  -- Impls, each with its methods' signatures. An impl whose trait has a superclass waits
  -- for its `supers`.
  let mut pending : Array (String × Json) := #[]
  let mut implsLeftOut : Array (String × String) := #[]
  for impl in impls do
    let implName ← stringField impl "name"
    match inDefinition implName (readImplementation catalog functionJson fuel impl) with
    | .ok signature =>
        catalog := { catalog with
          implementations := catalog.implementations.insert implName signature }
        if (catalog.superclasses signature.head).isEmpty then
          catalog := { catalog with supers := catalog.supers.insert implName [] }
        else
          pending := pending.push (implName, impl)
    | .error (.form reason) =>
        catalog := { catalog with leftOut := catalog.leftOut.insert implName reason }
        implsLeftOut := implsLeftOut.push (implName, reason)
    | .error error => throw error
  -- An impl's `supers` are read after those of each impl they name.
  for _ in [0:pending.size + 1] do
    let mut waiting : Array (String × Json) := #[]
    for (implName, impl) in pending do
      match inDefinition implName (readSupers catalog fuel impl) with
      | .ok evidence =>
          catalog := { catalog with supers := catalog.supers.insert implName evidence }
      | .error (.form reason) =>
          if reason = supersPending then
            waiting := waiting.push (implName, impl)
          else
            catalog := { catalog with leftOut := catalog.leftOut.insert implName reason }
            implsLeftOut := implsLeftOut.push (implName, reason)
      | .error error => throw error
    if waiting.size = pending.size then
      break
    pending := waiting
  for (implName, _) in pending do
    let reason := "superclass evidence that waits for its own"
    catalog := { catalog with leftOut := catalog.leftOut.insert implName reason }
    implsLeftOut := implsLeftOut.push (implName, reason)
  let mut implementations : Array (String × ProgramImplementationSignature) := #[]
  let mut methodFunctions : Array (String × String × Nat) := #[]
  for impl in impls do
    let implName ← stringField impl "name"
    let methodNames ← (← listField impl "methods").mapM fun method =>
      stringField method "function"
    match implsLeftOut.find? (·.1 = implName), catalog.implementations[implName]? with
    | none, some signature =>
        implementations := implementations.push (implName, signature)
        for (function, position) in methodNames.zip (List.range methodNames.length) do
          methodFunctions := methodFunctions.push (function, implName, position)
    | found, _ =>
        let reason := (found.map (·.2)).getD "it has no signature"
        catalog := { catalog with implementations := catalog.implementations.erase implName }
        leftOut := leftOut.push { name := implName, what := Kind.implementation.word, reason }
        for function in methodNames do
          leftOut := leftOut.push {
            name := function, what := Kind.method.word, reason := "its impl is left out" }
  -- Functions that are no impl's method.
  let mut signatures : Array (String × ProgramFunctionSignature) := #[]
  for function in functions do
    let documentName ← stringField function "name"
    if catalog.methodOf.contains documentName then
      if stringIntrinsics.contains documentName then
        bad s!"{documentName}: a string intrinsic must be a standalone function"
      continue
    let functionName := catalog.key .function documentName
    let read := readFunctionSignature catalog fuel function
    let checked : D ProgramFunctionSignature := match stringIntrinsics[documentName]? with
      | none => read
      | some op => (do
          let signature ← read
          validateStringIntrinsicHead op signature function
          pure signature).mapError fun
            | Err.form reason | Err.bad reason => .bad s!"invalid string intrinsic: {reason}"
    match inDefinition functionName checked with
    | .ok signature =>
        catalog := { catalog with functions := catalog.functions.insert functionName signature }
        signatures := signatures.push (functionName, signature)
    | .error (.form reason) =>
        catalog := { catalog with leftOut := catalog.leftOut.insert functionName reason }
        leftOut := leftOut.push { name := functionName, what := Kind.function.word, reason }
    | .error error => throw error
  let mut contractTable := #[]
  for contract in contracts do
    let contractName ← stringField contract "name"
    match inDefinition contractName (readContract catalog functions fuel contract) with
    | .ok entry => contractTable := contractTable.push entry
    | .error (.form reason) =>
        leftOut := leftOut.push { name := contractName, what := Kind.contract.word, reason }
    | .error error => throw error
  -- Bodies.
  let mut definitions : Array (String × FunctionDefinition) := #[]
  let mut methods : Array (String × MethodDefinition) := #[]
  let mut labelRequests : Array LabelRequest := #[]
  let mut labelUses : Array (String × LabelUse) := #[]
  let mut constantUses : Array (String × ConstantUse) := #[]
  let mut origins := {}
  for function in functions do
    let documentName ← stringField function "name"
    let method? := catalog.methodOf[documentName]?
    let functionName := if method?.isSome then documentName else catalog.key .function documentName
    -- The owner of the body, when the function has a signature.
    let owner? : Option Resolved.DeclarationId :=
      match method? with
      | some (implName, _) => (catalog.implementations[implName]?).map (·.id)
      | none => (catalog.functions[functionName]?).map (·.id)
    let some owner := owner? | continue
    let body? : Option (BodyDefinition × Array Nat) ← do
      if let some refused := field? function "refused" then
        let form := (refused.getStr?.toOption).getD refused.compress
        leftOut := leftOut.push {
          name := functionName, what := "body", reason := s!"refused by the writer: {form}" }
        pure none
      else if catalog.intrinsics.contains documentName then
        leftOut := leftOut.push {
          name := functionName, what := "body", reason := intrinsicReason }
        pure none
      else
        let read := do
          let head ← readFunctionHead catalog owner fuel function
          if let some op := stringIntrinsics[documentName]? then
            let (body, ends) ← stringIntrinsicBody catalog owner head fuel op
            return (body, ends, ({} : BodyLabels))
          readBodyWithLabels catalog owner head fuel (← listField function "body") profile labels
        match inDefinition functionName read with
        | .ok (body, ends, found) =>
          if !found.requests.isEmpty then
            labelRequests := labelRequests ++ found.requests
            leftOut := leftOut.push { name := functionName, what := "body", reason := pendingLabelReason }
            pure none
          else
            match validateBody body with
            | .ok () =>
                labelUses := labelUses ++ found.uses.map (functionName, ·)
                constantUses := constantUses ++ found.constants.map (functionName, ·)
                pure (some (body, ends))
            | .error reason =>
                leftOut := leftOut.push { name := functionName, what := "body", reason }
                pure none
        | .error (.form reason) =>
            leftOut := leftOut.push { name := functionName, what := "body", reason }
            pure none
        | .error error => throw error
    let some (body, ends) := body? | continue
    if let some origin := bodyOrigin? sourceFiles function documentName ends then
      origins := origins.insert functionName origin
    match method? with
    | some (_, index) => methods := methods.push (functionName, { id := ⟨owner, index⟩, body, headerRecipe := .primarySuffix })
    | none => definitions := definitions.push (functionName, { body })
  for (publicName, dict) in dictionaries do
    implementations := implementations.push (publicName, dict.signature)
    methodFunctions := methodFunctions.push (publicName ++ ".invoke", publicName, 0)
    methods := methods.push (publicName ++ ".invoke", dict.method)
  pure {
    name
    hash
    module
    dependency := base.map (·.identity)
    base := base.map (·.name)
    catalog
    ids
    dataTypes
    traits := traitSignatures
    implementations
    methodFunctions
    functions := signatures
    definitions
    methods
    origins
    contracts := contractTable
    leftOut
    labelRequests
    labelUses
    constantUses }

namespace Library

/-- The library's own entries of the catalog. -/
def ownSignatures (library : Library) : ProgramSignatures := {
  functions := library.functions.toList.map (·.2)
  implRules := library.implementations.toList.map (·.2.implRule)
  traits := library.traits.toList.map (·.2)
  implementations := library.implementations.toList.map (·.2)
  dataTypes := library.dataTypes.toList.map (·.2) }

/-- Bodies left out by the Yul decoder or the assembly binder check. -/
def waitsForAssembly (library : Library) : Array LeftOut :=
  library.leftOut.filter fun entry => entry.what == "body" && entry.reason.startsWith "assembly: "

end Library

/-- The count of what is left out for each reason, in the order the reasons first occur. -/
def NamedEntries.leftOutSummary (library : NamedEntries) : List (String × String × Nat) :=
  library.leftOut.foldl (init := []) fun summary entry =>
    if summary.any (fun row => row.1 == entry.what && row.2.1 == entry.reason) then
      summary.map fun row =>
        if row.1 == entry.what && row.2.1 == entry.reason then (row.1, row.2.1, row.2.2 + 1)
        else row
    else
      summary ++ [(entry.what, entry.reason, 1)]

abbrev Library.leftOutSummary (library : Library) := library.toNamedEntries.leftOutSummary

end Solcore.Prove.Load
