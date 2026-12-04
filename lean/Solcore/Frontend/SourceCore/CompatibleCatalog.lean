import Solcore.Frontend.SourceCore.RawMetadata
import Solcore.Frontend.SourceCore.Data

/-!
# Compatible catalog

The native representation of the historical source-value boundary. Main declaration:
`SourceCoreCompatibleCatalog.Checked`. This file stays below the value encoder:
`Tests.SourceCoreCompatiblePayload` in
`Solcore/Test/SourceSemantics/CoreLowering/Compatible/Payloads.lean` asserts that.
-/

section
-- leanmerge: from Solcore.Frontend.SourceCoreCompatibleCatalog
/-! A separate native representation for the historical source-value boundary.
Runtime-compatible nominal instantiations share one native data identity, while
raw metadata words remain in values. The strict catalog and its interpretation
are unchanged. Mapping entries use the ordinary ordered-list library; their
outer carrier additionally transports the raw header and its actual default.

Recursive definitions reserve their native identity before visiting payloads.
The final ordinary Core checker certifies this module's own definitions and
projections. No strict catalog projection is reinterpreted as a compatible one. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreCompatibleCatalog

open TypeSystem SourceInference
abbrev Metadata := SourceCoreRawMetadata.Metadata
abbrev Registry := SourceCoreRawMetadata.Registry
abbrev Limits := SourceCoreRawMetadata.Limits
abbrev Entry := SourceCoreDataCatalog.Entry

inductive Error where
  | catalog (error : SourceCoreDataCatalog.Error)
  | metadata (error : SourceCoreRawMetadata.Error)
  deriving Repr, DecidableEq

structure Catalog where
  entries : List Entry := []
  callableContracts : Bool := true
  deriving Repr

def Catalog.definitions (catalog : Catalog) : Core.DataEnvironment :=
  catalog.entries.map (fun entry => entry.definition.getD ⟨[]⟩)

def Catalog.functionType (catalog : Catalog) (parameter result : Core.Ty) : Core.Ty :=
  if catalog.callableContracts then Core.CallableContract.functionType parameter result
  else Core.TaggedFunction.functionType parameter result

def Catalog.identity? (catalog : Catalog) (type : Ty) : Option Core.DataTypeId :=
  (catalog.entries.zipIdx.find? (fun item => decide (item.1.sourceType = SourceCoreRawMetadata.runtimeType type))).map
    (fun item => ⟨item.2⟩)

def Catalog.project (catalog : Catalog) : Ty → Except Error Core.Ty
  | .constructor (.builtin .unit) => pure .unit
  | .constructor (.builtin .bool) => pure .bool
  | .constructor (.builtin .word) => pure .word
  | .constructor (.builtin (.fixed _)) => pure .word
  | .constructor (.builtin .integer) => pure .integer
  | type@(.constructor (.builtin .string)) => throw (.catalog (.missingRepresentation type))
  -- A memory array is a Core cell of its length, its default element and the mapping of
  -- its present elements from index to element, which `registerType` registers. A slice is
  -- the product of its base, its start and its length, and a memref the product of its
  -- array and its position. Any other application is a nominal type's.
  | .application function element =>
      match SourceCoreRawMetadata.runtimeType function with
      | .constructor (.builtin .memoryArray) => do
          let elementType ← catalog.project element
          match catalog.identity? (.mapping (.constructor (.builtin .word)) element) with
          | some identity => pure (.cell (.product .word (.product elementType (.namedData identity))))
          | none => throw (.catalog (.missingRepresentation
              (SourceCoreRawMetadata.runtimeType (.application function element))))
      | .constructor (.builtin .arraySlice) => do
          let baseType ← catalog.project element
          pure (.product baseType (.product .word .word))
      | .constructor (.builtin .memref) => do
          let elementType ← catalog.project element
          match catalog.identity? (.mapping (.constructor (.builtin .word)) element) with
          | some identity =>
              pure (.product (.cell (.product .word (.product elementType (.namedData identity)))) .word)
          | none => throw (.catalog (.missingRepresentation
              (SourceCoreRawMetadata.runtimeType (.application function element))))
      | _ => match catalog.identity? (.application function element) with
          | some identity => pure (.namedData identity)
          | none => throw (.catalog (.missingRepresentation
              (SourceCoreRawMetadata.runtimeType (.application function element))))
  -- The bare constructors name no source type.
  | type@(.constructor (.builtin .memoryArray))
  | type@(.constructor (.builtin .arrayObject))
  | type@(.constructor (.builtin .arraySlice))
  | type@(.constructor (.builtin .memref)) =>
      throw (.catalog (.missingRepresentation (SourceCoreRawMetadata.runtimeType type)))
  | .product left right => do pure (.product (← catalog.project left) (← catalog.project right))
  | .function parameter result => do
      pure (catalog.functionType (← catalog.project parameter) (← catalog.project result))
  | .comptime inner => catalog.project inner
  | .mapping key value => do
      let identity ← match catalog.identity? (.mapping key value) with
        | some identity => pure identity
        | none => throw (.catalog (.missingRepresentation (SourceCoreRawMetadata.runtimeType (.mapping key value))))
      let layout : Core.OrderedMapping.Layout := ⟨← catalog.project key, ← catalog.project value, identity⟩
      pure (SourceCoreMappingWithDefault.type layout)
  | type => match catalog.identity? type with
      | some identity => pure (.namedData identity)
      | none => throw (.catalog (.missingRepresentation (SourceCoreRawMetadata.runtimeType type)))

theorem Catalog.project_runtimeType (catalog : Catalog) (type : Ty) :
    catalog.project (SourceCoreRawMetadata.runtimeType type) = catalog.project type := by
  induction type <;> simp_all [Catalog.project, Catalog.identity?, SourceCoreRawMetadata.runtimeType,
    SourceCoreRawMetadata.runtimeType_idempotent] <;> rfl

private def reserve (catalog : Catalog) (type : Ty) (constructors : List ProgramDataConstructorId := []) :
    Core.DataTypeId × Catalog :=
  (⟨catalog.entries.length⟩, {catalog with entries := catalog.entries ++ [{sourceType := type, definition := none, constructors}]})

private def install (catalog : Catalog) (identity : Core.DataTypeId) (payloads : List Core.Ty) : Catalog :=
  {catalog with entries := catalog.entries.modify identity.index (fun entry => {entry with definition := some ⟨payloads⟩})}

def packTypes : List Core.Ty → Core.Ty
  | [] => .unit
  | [type] => type
  | type :: types => .product type (packTypes types)

private def exactData (signatures : ProgramSignatures) (id : Resolved.DeclarationId) : Except Error ProgramDataSignature :=
  match signatures.dataTypes.filter (fun signature => decide (signature.id = id)) with
  | [] => throw (.catalog (.missingData id))
  | [signature] => pure signature
  | _ => throw (.catalog (.ambiguousData id))

mutual
  def registerType (signatures : ProgramSignatures) (fuel : Nat) (catalog : Catalog) (original : Ty) :
      Except Error (Catalog × Core.Ty) := do
    let type := SourceCoreRawMetadata.runtimeType original
    unless SourceCoreDataCatalog.closed type do throw (.catalog (.openType original))
    if (catalog.identity? type).isSome then return (catalog, ← catalog.project type)
    match fuel with
    | 0 => throw (.catalog .exhausted)
    | fuel + 1 => match type with
      | .constructor (.builtin _) => pure (catalog, ← catalog.project type)
      | .product left right => do
          let (catalog, left) ← registerType signatures fuel catalog left
          let (catalog, right) ← registerType signatures fuel catalog right
          pure (catalog, .product left right)
      | .function parameter result => do
          let (catalog, parameter) ← registerType signatures fuel catalog parameter
          let (catalog, result) ← registerType signatures fuel catalog result
          pure (catalog, catalog.functionType parameter result)
      | .proxy inner => do
          let (identity, catalog) := reserve catalog type
          let (catalog, _) ← registerType signatures fuel catalog inner
          pure (install catalog identity [.word], .namedData identity)
      | .mapping key value => do
          let (identity, catalog) := reserve catalog type
          let (catalog, key) ← registerType signatures fuel catalog key
          let (catalog, value) ← registerType signatures fuel catalog value
          let layout : Core.OrderedMapping.Layout := ⟨key, value, identity⟩
          pure (install catalog identity layout.definition.constructorPayloadTypes, SourceCoreMappingWithDefault.type layout)
      | .application (.constructor (.builtin .memoryArray)) element => do
          let (catalog, _) ← registerType signatures fuel catalog
            (.mapping (.constructor (.builtin .word)) element)
          pure (catalog, ← catalog.project type)
      | .application (.constructor (.builtin .arraySlice)) base => do
          let (catalog, _) ← registerType signatures fuel catalog base
          pure (catalog, ← catalog.project type)
      | .application (.constructor (.builtin .memref)) element => do
          let (catalog, _) ← registerType signatures fuel catalog
            (.mapping (.constructor (.builtin .word)) element)
          pure (catalog, ← catalog.project type)
      | _ => do
          let (declaration, arguments) ← match SourceCoreDataCatalog.nominalParts type with
            | some parts => pure parts
            | none => throw (.catalog (.unsupportedType original))
          unless SourceCoreDataCatalog.typeNodes type ≤ SourceCoreDataCatalog.maxTypeNodes do
            throw (.catalog (.typeSizeExceeded declaration SourceCoreDataCatalog.maxTypeNodes))
          unless SourceCoreDataCatalog.layoutFinite signatures declaration do
            throw (.catalog (.nonRegularType declaration))
          let signature ← exactData signatures declaration
          unless signature.parameters.length = arguments.length do
            throw (.catalog (.parameterCount declaration signature.parameters.length arguments.length))
          unless signature.parameters.Nodup && (signature.constructors.map (·.id)).Nodup do
            throw (.catalog (.unsupportedType original))
          for constructor in signature.constructors do
            unless constructor.id.dataType = declaration do throw (.catalog (.malformedConstructor constructor.id))
          let substitution : ParameterSubstitution := signature.parameters.zip arguments
          let (identity, catalog) := reserve catalog type (signature.constructors.map (·.id))
          let (catalog, payloads) ← registerTypes signatures fuel catalog
            (signature.constructors.map (fun constructor => Ty.productMany (constructor.payloadTypes.map substitution.apply)))
          pure (install catalog identity (payloads.map (Core.Ty.product .word)), .namedData identity)

  def registerTypes (signatures : ProgramSignatures) (fuel : Nat) (catalog : Catalog) :
      List Ty → Except Error (Catalog × List Core.Ty)
    | [] => pure (catalog, [])
    | type :: types => match fuel with
      | 0 => throw (.catalog .exhausted)
      | fuel + 1 => do
          let (catalog, type) ← registerType signatures fuel catalog type
          let (catalog, types) ← registerTypes signatures fuel catalog types
          pure (catalog, type :: types)
end

mutual
  /-- Traverse original closed types, retaining every raw constructor
  instantiation and header. Seen raw types stop nominal recursion. -/
  def discoverMetadata (signatures : ProgramSignatures) (fuel : Nat) (seen : List Ty) (type : Ty) :
      Except Error (List Ty × List Metadata) := do
    unless SourceCoreDataCatalog.closed type do throw (.catalog (.openType type))
    if type ∈ seen then return (seen, [])
    match fuel with
    | 0 => throw (.catalog .exhausted)
    | fuel + 1 =>
      let seen := seen ++ [type]
      match type with
      | .constructor (.builtin _) => pure (seen, [])
      | .comptime inner => discoverMetadata signatures fuel seen inner
      | .product left right | .function left right => discoverMetadataList signatures fuel seen [left, right]
      | .proxy inner => do
          let (seen, metadata) ← discoverMetadata signatures fuel seen inner
          pure (seen, .proxy inner :: metadata)
      | .mapping key value => do
          let (seen, metadata) ← discoverMetadataList signatures fuel seen [key, value]
          pure (seen, .mapping key value :: metadata)
      -- A memory array's own mapping takes no metadata: only its element can.
      | .application (.constructor (.builtin .memoryArray)) element =>
          discoverMetadata signatures fuel seen element
      -- A slice's own product takes no metadata: only its base can.
      | .application (.constructor (.builtin .arraySlice)) base =>
          discoverMetadata signatures fuel seen base
      -- Nor does a memref's: only its element can.
      | .application (.constructor (.builtin .memref)) element =>
          discoverMetadata signatures fuel seen element
      | _ => do
          let (declaration, arguments) ← match SourceCoreDataCatalog.nominalParts type with
            | some parts => pure parts
            | none => throw (.catalog (.unsupportedType type))
          let signature ← exactData signatures declaration
          unless signature.parameters.length = arguments.length do
            throw (.catalog (.parameterCount declaration signature.parameters.length arguments.length))
          let substitution : ParameterSubstitution := signature.parameters.zip arguments
          let instantiations := signature.constructors.map (fun constructor => {
            constructor := constructor.id, parameterSubstitution := substitution,
            payloadTypes := constructor.payloadTypes.map substitution.apply, resultType := type : DataConstructorInstantiation })
          let (seen, metadata) ← discoverMetadataList signatures fuel seen (instantiations.flatMap (·.payloadTypes))
          pure (seen, instantiations.map SourceCoreRawMetadata.Metadata.constructor ++ metadata)

  def discoverMetadataList (signatures : ProgramSignatures) (fuel : Nat) (seen : List Ty) :
      List Ty → Except Error (List Ty × List Metadata)
    | [] => pure (seen, [])
    | type :: types => match fuel with
      | 0 => throw (.catalog .exhausted)
      | fuel + 1 => do
          let (seen, metadata) ← discoverMetadata signatures fuel seen type
          let (seen, rest) ← discoverMetadataList signatures fuel seen types
          pure (seen, metadata ++ rest)
end

structure Checked where
  catalog : Catalog
  definitionsTyped : catalog.definitions.WellFormed
  signatures : ProgramSignatures
  staticRegistry : Registry
  registryOwner : staticRegistry.signatures = signatures

/-- Signature ownership is retained beside the separately checked compatible
definitions. The static registry derives from original source metadata, never
from the canonical native type alone. -/
def prepare (signatures : ProgramSignatures) (fuel : Nat) (types : List Ty)
    (extraStaticMetadata : List Metadata := []) (limits : Limits := {})
    (callableContracts : Bool := true) : Except Error Checked := do
  let (catalog, _) ← registerTypes signatures fuel {callableContracts} types
  for (entry, index) in catalog.entries.zipIdx do
    if entry.definition.isNone then throw (.catalog (.unfinishedDefinition index))
  let (_, metadata) ← discoverMetadataList signatures fuel [] types
  match registered : SourceCoreRawMetadata.prepare signatures (metadata ++ extraStaticMetadata) limits with
  | .error error => throw (.metadata error)
  | .ok registry =>
      if accepted : catalog.definitions.isWellFormed = true then
        pure ⟨catalog, Core.DataEnvironment.isWellFormed_sound accepted, signatures, registry,
          SourceCoreRawMetadata.prepare_signatures registered⟩
      else throw (.catalog .invalidDefinitions)

private theorem bind_ok {α β ε : Type} {action : Except ε α} {next : α → Except ε β} {output : β}
    (accepted : action >>= next = .ok output) : ∃ value, action = .ok value ∧ next value = .ok output := by
  cases action with
  | error error => cases accepted
  | ok value => exact ⟨value, rfl, accepted⟩

/-- The catalog factory retains the supplied source signature owner. -/
theorem prepare_signatures {signatures : ProgramSignatures} {fuel : Nat} {types : List Ty}
    {metadata : List Metadata} {limits : Limits} {callableContracts : Bool} {checked : Checked}
    (accepted : prepare signatures fuel types metadata limits callableContracts = .ok checked) :
    checked.signatures = signatures := by
  unfold prepare at accepted
  obtain ⟨registered, _, accepted⟩ := bind_ok accepted
  rcases registered with ⟨catalog, nativeTypes⟩
  obtain ⟨_, _, accepted⟩ := bind_ok accepted
  obtain ⟨discovered, _, accepted⟩ := bind_ok accepted
  rcases discovered with ⟨seen, original⟩
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted; rfl
    · cases accepted

structure Projection (definitions : Core.DataEnvironment) where
  type : Core.Ty
  typed : type.WellFormed definitions
  deriving Repr

def Checked.project (checked : Checked) (type : Ty) : Except Error (Projection checked.catalog.definitions) := do
  let native ← checked.catalog.project type
  if accepted : native.isWellFormed checked.catalog.definitions = true then
    pure ⟨native, Core.Ty.isWellFormed_sound accepted⟩
  else throw (.catalog (.invalidProjection type native))

def Catalog.mappingLayout (catalog : Catalog) (key value : Ty) : Except Error Core.OrderedMapping.Layout := do
  let identity ← match catalog.identity? (.mapping key value) with
    | some identity => pure identity
    | none => throw (.catalog (.missingRepresentation (.mapping key value)))
  let layout : Core.OrderedMapping.Layout := ⟨← catalog.project key, ← catalog.project value, identity⟩
  unless catalog.definitions[identity.index]? = some layout.definition do
    throw (.catalog (.invalidProjection (.mapping key value) (SourceCoreMappingWithDefault.type layout)))
  pure layout

def Catalog.constructor? (catalog : Catalog) (instantiation : DataConstructorInstantiation) : Option Core.ConstructorId := do
  let identity ← catalog.identity? instantiation.resultType
  let entry ← catalog.entries[identity.index]?
  let (_, index) ← entry.constructors.zipIdx.find? (fun item => decide (item.1 = instantiation.constructor))
  pure ⟨identity, index⟩

def Checked.resolveConstructor (checked : Checked) (instantiation : DataConstructorInstantiation) : Except Error Core.ConstructorId := do
  unless SourceCoreRawMetadata.constructorAuthentic checked.signatures instantiation do
    throw (.metadata (.invalidConstructor instantiation))
  let constructor ← match checked.catalog.constructor? instantiation with
    | some constructor => pure constructor
    | none => throw (.catalog (.missingRepresentation instantiation.resultType))
  let payloads ← instantiation.payloadTypes.mapM checked.catalog.project
  unless checked.catalog.definitions.lookupConstructorPayloadType? constructor = some (.product .word (packTypes payloads)) do
    throw (.catalog (.malformedConstructor instantiation.constructor))
  pure constructor

end Solcore.Frontend.SourceCoreCompatibleCatalog
end

section
-- leanmerge: from Solcore.Frontend.SourceCoreCompatibleDataEquality
/-! Comparators for the separate source-compatible representation. Proxy
payloads and nominal payload prefixes retain raw metadata words. Mapping
values compare false, as do anonymous functions; named callable comparison
observes identity independently of its call descriptor.

Preparation uses general optional cells for mutually recursive comparators.
The native checker validates these actual compatible definitions. This module
makes no unconditional termination claim and does not reuse strict receipts. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreCompatibleDataEquality
open Core
abbrev Catalog := SourceCoreCompatibleCatalog.Catalog
abbrev Checked := SourceCoreCompatibleCatalog.Checked
abbrev comparatorType := SourceCoreDataEquality.comparatorType

inductive Error where
  | catalog (error : SourceCoreCompatibleCatalog.Error)
  | exhausted
  | unsupportedCarrier (type : Core.Ty)
  | missingEntry (id : DataTypeId)
  | missingDefinition (id : DataTypeId)
  | checkFailed (expected : Core.Ty) (actual : Option Core.Ty)
  deriving Repr, DecidableEq

def referenceIndex (catalog : Catalog) (depth : Nat) (id : DataTypeId) : Nat :=
  depth + (catalog.entries.length - 1 - id.index)

/-- The mapping's public carrier contains its metadata and transported
default. Those fields do not make source mapping equality reflexive. -/
def isMappingCarrier (catalog : Catalog) (type : Core.Ty) : Bool :=
  match type with
  | .product .word (.product (.sum .unit _) (.namedData id)) =>
      match catalog.entries[id.index]? with
      | some entry => match entry.sourceType with
          | .mapping _ _ => match catalog.project entry.sourceType with
              | .ok projected => projected == type
              | .error _ => false
          | _ => false
      | none => false
  | _ => false

def compareType (fuel : Nat) (catalog : Catalog) (depth : Nat)
    (type : Core.Ty) (left right : Expr) : Except Error Expr :=
  match fuel with
  | 0 => throw .exhausted
  | fuel + 1 =>
    if isMappingCarrier catalog type then pure (.bool false)
    else match type with
    | .unit => pure (.bool true)
    | .bool => pure (.ifE left right (.unary .boolNot right))
    | .word => pure (.binary .wordEq left right)
    | .integer => pure (.binary .integerEq left right)
    | .product (.sum .unit .word) (.function _ (.sum .word _)) =>
        pure (SourceCoreDataEquality.functionEqual left right)
    | .product first second => do
        if catalog.callableContracts && SourceCoreDataEquality.isCallableContractType type then
          pure (SourceCoreDataEquality.functionEqual (.first left) (.first right))
        else
          pure (.ifE
            (← compareType fuel catalog depth first (.first left) (.first right))
            (← compareType fuel catalog depth second (.second left) (.second right))
            (.bool false))
    | .namedData id => do
        let entry ← match catalog.entries[id.index]? with
          | some entry => pure entry
          | none => throw (.missingEntry id)
        match entry.sourceType with
        | .mapping _ _ => pure (.bool false)
        | _ => pure (SourceCoreDataEquality.invoke (.var (referenceIndex catalog depth id)) left right)
    | _ => throw (.unsupportedCarrier type)

def nominalBody (fuel : Nat) (catalog : Catalog) (id : DataTypeId)
    (payloads : List Core.Ty) : Except Error Expr := do
  let branches ← payloads.zipIdx.mapM fun (payload, leftIndex) => do
    let inner ← payloads.zipIdx.mapM fun (_, rightIndex) => do
      if leftIndex = rightIndex then compareType fuel catalog 3 payload (.var 1) (.var 0)
      else pure (.bool false)
    pure (.matchData id .bool (.second (.var 1)) inner)
  pure (.matchData id .bool (.first (.var 0)) branches)

def helperBody (fuel : Nat) (catalog : Catalog) (id : DataTypeId) : Except Error Expr := do
  let entry ← match catalog.entries[id.index]? with
    | some entry => pure entry | none => throw (.missingEntry id)
  match entry.sourceType with
  | .mapping _ _ => pure (.bool false)
  | _ =>
      let definition ← match entry.definition with
        | some definition => pure definition | none => throw (.missingDefinition id)
      nominalBody fuel catalog id definition.constructorPayloadTypes

def allocate (catalog : Catalog) (next : Expr) : Expr :=
  (catalog.entries.zipIdx).foldr (fun (_, index) next =>
    .letE (OptionalCell.allocate (comparatorType (.namedData ⟨index⟩))) next) next

def install (catalog : Catalog) (bodies : List Expr) (next : Expr) : Expr :=
  (bodies.zipIdx).foldr (fun (body, index) next =>
    .letE (.storeCell (.var (referenceIndex catalog 0 ⟨index⟩))
      (.inRight .unit (.lambda (.product (.namedData ⟨index⟩) (.namedData ⟨index⟩)) .bool body)))
      (next.weakenAt 0)) next

/-- The data types a Core type names, by index, in its order. -/
def namedIn : Core.Ty → List Nat
  | .namedData id => [id.index]
  | .product left right | .function left right | .sum left right => namedIn left ++ namedIn right
  | .cell inner => namedIn inner
  | .unit | .bool | .word | .integer => []

/-- The data types that an entry's payloads name. -/
def payloadNames (catalog : Catalog) (index : Nat) : List Nat :=
  match catalog.entries[index]? with
  | some entry => match entry.definition with
      | some definition => definition.constructorPayloadTypes.flatMap namedIn
      | none => []
  | none => []

/-- The data types that a comparison at `type` reaches: those `type` names, then those their
payloads name, within as many rounds as the catalog has entries. -/
def reached (catalog : Catalog) (type : Core.Ty) : List Nat :=
  (List.range catalog.entries.length).foldl
    (fun found _ => (found ++ found.flatMap (payloadNames catalog)).eraseDups)
    (namedIn type).eraseDups

/-- Each entry's helper, and `.bool false`, never called, for an entry whose payloads hold a
carrier that `compareType` does not compare, such as a memory array's cell: a comparison that
reaches such an entry is refused where it is prepared. -/
def helperBodies (fuel : Nat) (catalog : Catalog) : Except Error (List Expr) :=
  catalog.entries.zipIdx.mapM fun (_, index) =>
    match helperBody fuel catalog ⟨index⟩ with
    | .error (.unsupportedCarrier _) => pure (.bool false)
    | result => result

structure Prepared (checked : Checked) where
  sourceType : TypeSystem.Ty
  type : Core.Ty
  projection : checked.catalog.project sourceType = .ok type
  compilationFuel : Nat
  /-- The data types the comparison reaches: every one its type names, and every one their
  payloads name, each with its own helper. -/
  reachedTypes : List Nat
  reachedCovers : ∀ index ∈ namedIn type, index ∈ reachedTypes
  reachedClosed : ∀ index ∈ reachedTypes, ∀ named ∈ payloadNames checked.catalog index,
    named ∈ reachedTypes
  reachedBodies : List Expr
  reachedGenerated :
    reachedTypes.mapM (fun index => helperBody compilationFuel checked.catalog ⟨index⟩) =
      .ok reachedBodies
  bodies : List Expr
  bodiesGenerated : helperBodies compilationFuel checked.catalog = .ok bodies
  body : Expr
  bodyGenerated : compareType compilationFuel checked.catalog 1 type (.first (.var 0)) (.second (.var 0)) = .ok body
  expression : Expr
  expression_eq : expression = allocate checked.catalog
    (install checked.catalog bodies (.lambda (.product type type) .bool body))
  typed : HasType [] expression (comparatorType type) checked.catalog.definitions

def prepare (fuel : Nat) (checked : Checked) (sourceType : TypeSystem.Ty) : Except Error (Prepared checked) := do
  match projected : checked.catalog.project sourceType with
  | .error error => throw (.catalog error)
  | .ok type =>
      let found := reached checked.catalog type
      if reach : (namedIn type).all found.contains = true ∧
          found.all (fun index => (payloadNames checked.catalog index).all found.contains) =
            true then
        match reachedOk : found.mapM (fun index => helperBody fuel checked.catalog ⟨index⟩) with
        | .error error => throw error
        | .ok reachedBodies =>
            match generated : helperBodies fuel checked.catalog with
            | .error error => throw error
            | .ok bodies =>
                match bodyGenerated : compareType fuel checked.catalog 1 type
                    (.first (.var 0)) (.second (.var 0)) with
                | .error error => throw error
                | .ok body =>
                    let expression := allocate checked.catalog (install checked.catalog bodies
                      (.lambda (.product type type) .bool body))
                    if accepted : infer? [] expression checked.catalog.definitions =
                        some (comparatorType type) then
                      pure ⟨sourceType, type, projected, fuel, found,
                        fun index member => by simpa using List.all_eq_true.mp reach.1 index member,
                        fun index member named namedMember => by
                          simpa using List.all_eq_true.mp (List.all_eq_true.mp reach.2 index member)
                            named namedMember,
                        reachedBodies, reachedOk, bodies, generated, body, bodyGenerated,
                        expression, rfl, infer_sound accepted⟩
                    else throw (.checkFailed (comparatorType type)
                      (infer? [] expression checked.catalog.definitions))
      else throw .exhausted

end Solcore.Frontend.SourceCoreCompatibleDataEquality
end
