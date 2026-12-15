import Solcore.Frontend.SourceCore.Data
import Solcore.Frontend.SourceCore.Lowering

/-!
# Lowering of data expressions

Data leaves in a caller-owned traversal, and the metadata projection shared with function lowering.
Main declarations: `SourceCoreDataExpressions`, `SourceCoreGeneralTypes`.
-/

section
-- leanmerge: from Solcore.Frontend.SourceCoreDataExpressions
/-! Data-expression leaves for a caller-owned expression traversal. Children
use the supplied policy, so functions, captures, and control flow keep their
existing lowering. Mapping absence uses the caller's diagnostic token; its
source diagnostic table must classify that token separately from local reads. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreDataExpressions

open SourceInference
abbrev Scope := SourceCoreBasic.Scope
abbrev Error := SourceCoreBasic.Error
abbrev LoweredExpr := SourceCoreBasic.LoweredExpr
abbrev Checked := SourceCoreDataCatalog.Checked
abbrev ExpressionLowerer := Nat → TypedSource → Scope → ExpressionId →
  (ExpressionId → Core.Word) → Except Error LoweredExpr

/-- Ordinary constructor application after successful left-to-right packing. -/
def construct (constructor : Core.ConstructorId) (arguments : Core.Expr) : Core.Expr :=
  Core.LanguageResult.bind (.namedData constructor.owner) arguments
    (Core.LanguageResult.success (.construct constructor (.var 0)))

def projectPacked (index : Nat) : List Core.Ty → Core.Expr → Core.Expr
  | [], _ => .unit
  | [_], bundle => bundle
  | _ :: second :: rest, bundle =>
    if index = 0 then .first bundle else projectPacked (index - 1) (second :: rest) (.second bundle)

def member (dataType : Core.DataTypeId) (result : Core.Ty) (branches : List Core.Expr)
    (base : Core.Expr) : Core.Expr :=
  Core.LanguageResult.bind result base (.matchData dataType (Core.LanguageResult.resultType result) (.var 0) branches)

/-- Source mapping locals materialize an empty mapping on their first read.
Allocation of the optional binding itself remains the ordinary let behavior. -/
def readMapping (layout : Core.OrderedMapping.Layout) (reference : Core.Expr) : Core.Expr :=
  .letE reference
    (.caseE (.loadCell (.var 0))
      (.letE (.storeCell (.var 1) (.inRight .unit (Core.OrderedMapping.empty layout)))
        (Core.LanguageResult.success (Core.OrderedMapping.empty layout)))
      (Core.LanguageResult.success (.var 0)))

/-- Base and key effects precede comparator initialization and lookup. The
optional library result leaves default/failure policy entirely at this layer. -/
def index (layout : Core.OrderedMapping.Layout) (comparison default base key : Core.Expr)
    (missing : Core.Word) : Core.Expr :=
  Core.LanguageResult.bind layout.valueType base
    (Core.LanguageResult.bind layout.valueType (key.weakenAt 0)
      (Core.LanguageResult.bind layout.valueType
        (Core.OrderedMapping.lookup layout (comparison.weakenAt 0 |>.weakenAt 0) (.var 1) (.var 0))
        (.caseE (.var 0)
          (.caseE (default.weakenAt 0 |>.weakenAt 0 |>.weakenAt 0 |>.weakenAt 0)
            (Core.LanguageResult.failure layout.valueType (.word missing))
            (Core.LanguageResult.success (.var 0)))
          (Core.LanguageResult.success (.var 0)))))

/-- The first length that `new T[](n)` rejects with `Panic(0x41)`, as std's allocation check does and as the source
semantics' `newArrayLengthLimit` is. -/
def arrayLengthLimit : Nat := 2 ^ 251 - 1

/-- `new T[](n)`: the length's effects, then `Panic(0x41)` from `arrayLengthLimit` on, else a
fresh cell of the length, the default element and no present element. -/
def newArray (layout : Core.OrderedMapping.Layout) (default length : Core.Expr) : Core.Expr :=
  let contents := Core.Ty.product .word (.product layout.valueType layout.type)
  Core.LanguageResult.bind (.cell contents) length
    (.ifE (Core.Expr.wordLt (.var 0) (.word (Core.Word.ofNatModulo arrayLengthLimit)))
      (Core.LanguageResult.success
        (.newCell contents (.pair (.var 0) (.pair (default.weakenAt 0) (Core.OrderedMapping.empty layout)))))
      (Core.LanguageResult.failure (.cell contents)
        (.word (SourceCorePanics.reason SourceCorePanics.allocation))))

/-- A memory array literal's entries: the packed values of its elements from
`index` on, each at its own index. -/
def arrayLiteralEntries (layout : Core.OrderedMapping.Layout) :
    Nat → Nat → Core.Expr → Core.Expr
  | _, 0, _ => Core.OrderedMapping.empty layout
  | index, 1, value =>
      Core.OrderedMapping.cons layout (.word (Core.Word.ofNatModulo index)) value
        (Core.OrderedMapping.empty layout)
  | index, count + 2, value =>
      Core.OrderedMapping.cons layout (.word (Core.Word.ofNatModulo index)) (.first value)
        (arrayLiteralEntries layout (index + 1) (count + 1) (.second value))

/-- `[e₀, …, eₙ₋₁]`: the elements' effects from left to right, packed as a call's
arguments are, then a new cell of the length `n`, the array's default element and
the element at each index below `n`. -/
def arrayLiteral (layout : Core.OrderedMapping.Layout) (default elements : Core.Expr)
    (count : Nat) : Core.Expr :=
  let contents := Core.Ty.product .word (.product layout.valueType layout.type)
  Core.LanguageResult.bind (.cell contents) elements
    (Core.LanguageResult.success
      (.newCell contents (.pair (.word (Core.Word.ofNatModulo count))
        (.pair (default.weakenAt 0) (arrayLiteralEntries layout 0 count (.var 0))))))

/-- A memory array's length: the first component of its cell. -/
def arrayLength (base : Core.Expr) : Core.Expr :=
  Core.LanguageResult.bind .word base (Core.LanguageResult.success (.first (.loadCell (.var 0))))

/-- `a[i]`: the array's, then the index's effects, then `Panic(0x32)` from the array's length
on, else the element present at the index, or the array's default element. -/
def arrayIndex (layout : Core.OrderedMapping.Layout) (comparison base index : Core.Expr) :
    Core.Expr :=
  Core.LanguageResult.bind layout.valueType base
    (Core.LanguageResult.bind layout.valueType (index.weakenAt 0)
      (.ifE (Core.Expr.wordLt (.var 0) (.first (.loadCell (.var 1))))
        (Core.LanguageResult.bind layout.valueType
          (Core.OrderedMapping.lookup layout (comparison.weakenAt 0 |>.weakenAt 0)
            (.second (.second (.loadCell (.var 1)))) (.var 0))
          (.caseE (.var 0)
            (Core.LanguageResult.success (.first (.second (.loadCell (.var 3)))))
            (Core.LanguageResult.success (.var 0))))
        (Core.LanguageResult.failure layout.valueType
          (.word (SourceCorePanics.reason SourceCorePanics.outOfBounds)))))

/-- A view's shape, read from its Core type: a memory array's cell, with the layout of its
present elements, inside `depth` slices, each the product of its base, its start and its
length. -/
def viewShape? : Core.Ty → Option (Nat × Core.OrderedMapping.Layout)
  | .cell (.product .word (.product elementType (.namedData identity))) =>
      some (0, ⟨.word, elementType, identity⟩)
  | .product base (.product .word .word) =>
      (viewShape? base).map fun (depth, layout) => (depth + 1, layout)
  | _ => none

/-- A pure view's length inside `depth` slices: an array cell's first component, or a slice's
own, as the source semantics' `ViewLength`. -/
def viewLength : Nat → Core.Expr → Core.Expr
  | 0, view => .first (.loadCell view)
  | _ + 1, view => .second (.second view)

/-- The memory array under a pure view inside `depth` slices: each slice's base in turn. -/
def viewArray : Nat → Core.Expr → Core.Expr
  | 0, view => view
  | depth + 1, view => viewArray depth (.first view)

/-- A slice's length: the last component of the product of its base, its start and its
length. -/
def sliceLength (base : Core.Expr) : Core.Expr :=
  Core.LanguageResult.bind .word base (Core.LanguageResult.success (.second (.second (.var 0))))

/-- The element of a pure view at a pure word position, as the source semantics' `ViewReads`:
inside a slice, `Panic(0x32)` from the slice's length on, else its base's element at the
slice's start plus the position, down to the array's cell, which `arrayIndex` reads. -/
def viewRead (layout : Core.OrderedMapping.Layout) (comparison : Core.Expr) :
    Nat → Core.Expr → Core.Expr → Core.Expr
  | 0, view, position =>
      arrayIndex layout comparison (Core.LanguageResult.success view)
        (Core.LanguageResult.success position)
  | depth + 1, view, position =>
      .ifE (Core.Expr.wordLt position (.second (.second view)))
        (viewRead layout comparison depth (.first view)
          (.binary .wordAdd (.first (.second view)) position))
        (Core.LanguageResult.failure layout.valueType
          (.word (SourceCorePanics.reason SourceCorePanics.outOfBounds)))

/-- `a[i]` on a view inside `depth` slices: the view's, then the index's effects, then the
view's element at the index (`viewRead`). An array's read is `arrayIndex`. -/
def viewIndex (layout : Core.OrderedMapping.Layout) (comparison : Core.Expr) (depth : Nat)
    (base index : Core.Expr) : Core.Expr :=
  match depth with
  | 0 => arrayIndex layout comparison base index
  | depth + 1 =>
      Core.LanguageResult.bind layout.valueType base
        (Core.LanguageResult.bind layout.valueType (index.weakenAt 0)
          (viewRead layout ((comparison.weakenAt 0).weakenAt 0) (depth + 1) (.var 1) (.var 0)))

/-- `a[s:e]`, `a[s:]`, `a[:e]` and `a[:]` on a view of Core type `baseType` inside `depth`
slices: the base's, then the present bounds' effects from left to right, an absent start as 0
and an absent stop as the base's length, as std's `sliceFrom`, `sliceTo` and `sliceAll` fill
them; then `Panic(0x32)` unless `s ≤ e ≤ length`, else the base, `s` and `e − s`. -/
def arraySlice (baseType : Core.Ty) (depth : Nat) (base : Core.Expr)
    (start stop : Option Core.Expr) : Core.Expr :=
  let sliceType := Core.Ty.product baseType (.product .word .word)
  let outOfBounds := Core.LanguageResult.failure sliceType
    (.word (SourceCorePanics.reason SourceCorePanics.outOfBounds))
  let made (view first last : Core.Expr) : Core.Expr :=
    .ifE (Core.Expr.wordLe first last)
      (.ifE (Core.Expr.wordLe last (viewLength depth view))
        (Core.LanguageResult.success (.pair view (.pair first (.binary .wordSub last first))))
        outOfBounds)
      outOfBounds
  Core.LanguageResult.bind sliceType base <|
    match start, stop with
    | some start, some stop =>
        Core.LanguageResult.bind sliceType (start.weakenAt 0)
          (Core.LanguageResult.bind sliceType ((stop.weakenAt 0).weakenAt 0)
            (made (.var 2) (.var 1) (.var 0)))
    | some start, none =>
        Core.LanguageResult.bind sliceType (start.weakenAt 0)
          (made (.var 1) (.var 0) (viewLength depth (.var 1)))
    | none, some stop =>
        Core.LanguageResult.bind sliceType (stop.weakenAt 0)
          (made (.var 1) (.word Core.Word.zero) (.var 0))
    | none, none => made (.var 0) (.word Core.Word.zero) (viewLength depth (.var 0))

/-- The helper of a slice's copy, at entry its argument, the slice and a position, then its
self reference: below the slice's length, the slice's element at the position (`viewRead`),
then the elements from the next position on, each at its own position; from the length on, no
element. -/
def sliceCopyBody (layout : Core.OrderedMapping.Layout) (comparison : Core.Expr) (depth : Nat)
    (sliceType : Core.Ty) : Core.Expr :=
  .ifE (Core.Expr.wordLt (.second (.var 0)) (viewLength depth (.first (.var 0))))
    (Core.LanguageResult.bind layout.type
      (viewRead layout comparison depth (.first (.var 0)) (.second (.var 0)))
      (Core.LanguageResult.bind layout.type
        (Core.OrderedMapping.invoke (.product sliceType .word) layout.type (.var 2)
          (.pair (.first (.var 1))
            (.binary .wordAdd (.second (.var 1)) (.word (Core.Word.ofNatModulo 1)))))
        (Core.LanguageResult.success
          (Core.OrderedMapping.cons layout (.second (.var 2)) (.var 1) (.var 0)))))
    (Core.LanguageResult.success (Core.OrderedMapping.empty layout))

/-- `toArray(s)` on a slice of Core type `sliceType` inside `depth` slices: the slice's effects,
then its elements from position 0 on (`sliceCopyBody`), then a new cell of the slice's length,
the default element of the array under it and those elements, as the source semantics'
`ViewCopies` and its allocation. -/
def sliceCopy (layout : Core.OrderedMapping.Layout) (comparison : Core.Expr) (depth : Nat)
    (sliceType : Core.Ty) (slice : Core.Expr) : Core.Expr :=
  let contents := Core.Ty.product .word (.product layout.valueType layout.type)
  -- The helper's body is four binders below the copy: the slice, the helper's argument, its
  -- self cell and its parameter.
  let bodyComparison := (((comparison.weakenAt 0).weakenAt 0).weakenAt 0).weakenAt 0
  Core.LanguageResult.bind (.cell contents) slice
    (Core.LanguageResult.bind (.cell contents)
      (Core.OrderedMapping.runHelper (.product sliceType .word) layout.type
        (sliceCopyBody layout bodyComparison depth sliceType)
        (.pair (.var 0) (.word Core.Word.zero)))
      (Core.LanguageResult.success
        (.newCell contents (.pair (viewLength depth (.var 1))
          (.pair (.first (.second (.loadCell (viewArray depth (.var 1))))) (.var 0))))))

/-- A memref's layout, read from its Core type: the product of a memory array's cell, with
the layout of its present elements, and a word position. -/
def memrefLayout? : Core.Ty → Option Core.OrderedMapping.Layout
  | .product (.cell (.product .word (.product elementType (.namedData identity)))) .word =>
      some ⟨.word, elementType, identity⟩
  | _ => none

/-- `lidx(a, i)` on an array whose present elements have `layout`: the array's, then the
index's effects, then `Panic(0x32)` from the array's length on, else the memref, the pair of
the array and the index, as std's `LValueIdxAccess`. -/
def elementRef (layout : Core.OrderedMapping.Layout) (base index : Core.Expr) : Core.Expr :=
  let referenceType := Core.Ty.product (.cell (.product .word (.product layout.valueType layout.type))) .word
  Core.LanguageResult.bind referenceType base
    (Core.LanguageResult.bind referenceType (index.weakenAt 0)
      (.ifE (Core.Expr.wordLt (.var 0) (.first (.loadCell (.var 1))))
        (Core.LanguageResult.success (.pair (.var 1) (.var 0)))
        (Core.LanguageResult.failure referenceType
          (.word (SourceCorePanics.reason SourceCorePanics.outOfBounds)))))

/-- `CanStore.load(r)`: the memref's effects, then the element at its position in its array,
as a read's (`viewRead`). The position is below the array's length, which no write changes, so
the read's check passes. -/
def memrefLoad (layout : Core.OrderedMapping.Layout) (comparison reference : Core.Expr) :
    Core.Expr :=
  Core.LanguageResult.bind layout.valueType reference
    (viewRead layout (comparison.weakenAt 0) 0 (.first (.var 0)) (.second (.var 0)))

/-- `CanStore.store(r, v)`: the memref's, then the value's effects, then its array's cell takes
the value at its position, keeping its length and default element, as an element write's last
array does (`arrayElementWrite`), and the store gives `()`. -/
def memrefStore (layout : Core.OrderedMapping.Layout) (comparison reference value : Core.Expr) :
    Core.Expr :=
  Core.LanguageResult.bind .unit reference
    (Core.LanguageResult.bind .unit (value.weakenAt 0)
      (Core.LanguageResult.bind .unit
        (Core.OrderedMapping.insert layout ((comparison.weakenAt 0).weakenAt 0)
          (.second (.second (.loadCell (.first (.var 1))))) (.second (.var 1)) (.var 0))
        (.letE (.storeCell (.first (.var 2)) (.pair (.first (.loadCell (.first (.var 2))))
            (.pair (.first (.second (.loadCell (.first (.var 2))))) (.var 0))))
          (Core.LanguageResult.success .unit))))

private def project (checked : Checked) (node : ExpressionNode) (type : TypeSystem.Ty) : Except Error Core.Ty :=
  (checked.project type).mapError (fun _ => .unsupportedExpression node.id node.form) |>.map (·.type)

def readExpression (checked : Checked) (source : TypedSource) (id : ExpressionId) :
    Except Error (ExpressionNode × Core.Ty) := do
  if id.occurrence.owner ≠ source.owner then throw (.ownerMismatch source.owner id.occurrence.owner)
  let node ← match source.lookupExpression? id with
    | some node => pure node
    | none => throw (.missingExpression id)
  unless node.requirements.isEmpty do throw (.requirementsPresent id)
  unless node.coercions.isEmpty do throw (.coercionsPresent id)
  pure (node, ← project checked node node.type)

private def memberBranches (checked : Checked) (signatures : ProgramSignatures)
    (node : ExpressionNode) (baseType : TypeSystem.Ty) (result : Core.Ty) (index : Nat) :
    Except Error (Core.DataTypeId × List Core.Expr) := do
  let baseType := SourceCoreDataCatalog.erase baseType
  let (declaration, arguments) ← match SourceCoreDataCatalog.nominalParts baseType with
    | some parts => pure parts
    | none => throw (.unsupportedExpression node.id node.form)
  let signature ← match signatures.dataTypes.filter (fun data => decide (data.id = declaration)) with
    | [signature] => pure signature
    | _ => throw (.unsupportedExpression node.id node.form)
  unless signature.parameters.length = arguments.length && !signature.constructors.isEmpty do
    throw (.unsupportedExpression node.id node.form)
  let dataType ← match checked.catalog.identity? baseType with
    | some id => pure id
    | none => throw (.unsupportedExpression node.id node.form)
  let substitution : TypeSystem.ParameterSubstitution := signature.parameters.zip arguments
  let branches ← signature.constructors.zipIdx.mapM fun (constructor, position) => do
    let payloadTypes := constructor.payloadTypes.map substitution.apply
    let instantiation : DataConstructorInstantiation := {
      constructor := constructor.id, parameterSubstitution := substitution,
      payloadTypes, resultType := baseType
    }
    let resolved ← (checked.catalog.resolveConstructor signatures instantiation).mapError
      (fun _ => SourceCoreBasic.Error.unsupportedExpression node.id node.form)
    unless resolved.owner = dataType && resolved.index = position do
      throw (.unsupportedExpression node.id node.form)
    let selected ← match payloadTypes[index]? with
      | some selected => pure selected
      | none => throw (.unsupportedExpression node.id node.form)
    let selected ← project checked node selected
    SourceCoreBasic.ensureType (.occurrence node.id.occurrence) result selected
    let payloadTypes ← payloadTypes.mapM (project checked node)
    pure (Core.LanguageResult.success (projectPacked index payloadTypes (.var 0)))
  pure (dataType, branches)

/-- Only data forms are handled here. Recursion belongs to `lowerChild`.
Constructor metadata is authenticated against the exact signature catalog. -/
def lowerWithReasons (fuel : Nat) (checked : Checked) (signatures : ProgramSignatures)
    (lowerChild : ExpressionLowerer) (source : TypedSource) (scope : Scope)
    (id : ExpressionId) (reasonAt : ExpressionId → Core.Word) : Except Error LoweredExpr := do
  match fuel with
  | 0 => throw (.traversalExhausted (.occurrence id.occurrence))
  | fuel + 1 =>
    let (node, type) ← readExpression checked source id
    let site := SourceCoreElaboration.ErrorSite.occurrence id.occurrence
    match node.form with
    | .constructor instantiation arguments =>
      unless node.type = instantiation.resultType do throw (.unsupportedExpression id node.form)
      unless arguments.length = instantiation.payloadTypes.length do throw (.unsupportedExpression id node.form)
      let constructor ← (checked.catalog.resolveConstructor signatures instantiation).mapError
        (fun _ => SourceCoreBasic.Error.unsupportedExpression id node.form)
      SourceCoreBasic.ensureType site type (.namedData constructor.owner)
      let lowered ← (arguments.zip instantiation.payloadTypes).mapM fun (argument, expected) => do
        let expected ← project checked node expected
        let argument ← lowerChild fuel source scope argument reasonAt
        SourceCoreBasic.ensureType site expected argument.type
        pure argument
      pure ⟨type, construct constructor (SourceCoreCalls.packArguments lowered).expression⟩
    | .proxy inner =>
      unless node.type = .proxy inner do throw (.unsupportedExpression id node.form)
      let identity ← match checked.catalog.identity? (.proxy inner) with
        | some identity => pure identity
        | none => throw (.unsupportedExpression id node.form)
      SourceCoreBasic.ensureType site type (.namedData identity)
      unless checked.catalog.definitions.lookupConstructorPayloadType? ⟨identity, 0⟩ = some .unit do
        throw (.unsupportedExpression id node.form)
      pure ⟨type, Core.LanguageResult.success (.construct ⟨identity, 0⟩ .unit)⟩
    | .member base _ index =>
      let (baseNode, baseType) ← readExpression checked source base
      let (dataType, branches) ← memberBranches checked signatures node baseNode.type type index
      SourceCoreBasic.ensureType site (.namedData dataType) baseType
      let base ← lowerChild fuel source scope base reasonAt
      SourceCoreBasic.ensureType site baseType base.type
      pure ⟨type, member dataType type branches base.expression⟩
    | .index base key =>
      let (baseNode, baseType) ← readExpression checked source base
      let (keyType, valueType) ← match SourceCoreDataCatalog.erase baseNode.type with
        | .mapping key value => pure (key, value)
        | _ => throw (.unsupportedExpression id node.form)
      let keyProjected ← project checked node keyType
      let valueProjected ← project checked node valueType
      SourceCoreBasic.ensureType site valueProjected type
      let identity ← match checked.catalog.identity? (.mapping keyType valueType) with
        | some identity => pure identity
        | none => throw (.unsupportedExpression id node.form)
      let layout : Core.OrderedMapping.Layout := ⟨keyProjected, valueProjected, identity⟩
      unless checked.catalog.definitions[identity.index]? = some layout.definition do
        throw (.unsupportedExpression id node.form)
      SourceCoreBasic.ensureType site layout.type baseType
      let base ← lowerChild fuel source scope base reasonAt
      let key ← lowerChild fuel source scope key reasonAt
      SourceCoreBasic.ensureType site layout.type base.type
      SourceCoreBasic.ensureType site keyProjected key.type
      let comparison ← (SourceCoreDataEquality.prepare fuel checked keyType).mapError
        (fun _ => SourceCoreBasic.Error.unsupportedExpression id node.form)
      let default ← (SourceCoreDefaultValue.prepare fuel checked valueType).mapError
        (fun _ => SourceCoreBasic.Error.unsupportedExpression id node.form)
      pure ⟨type, SourceCoreDataExpressions.index layout comparison.expression default.expression
        base.expression key.expression (reasonAt id)⟩
    | _ => throw (.unsupportedExpression id node.form)

/-- Adapter matching SourceCoreFunctions' leaf callback: static catalog and
signatures are captured at compile time. -/
def leafLowerer (checked : Checked) (signatures : ProgramSignatures) :
    ExpressionLowerer → ExpressionLowerer := fun child fuel source scope id reasonAt =>
  lowerWithReasons fuel checked signatures child source scope id reasonAt

structure Certified (checked : Checked) (context : Core.Context) where
  lowered : LoweredExpr
  typed : Core.HasType context lowered.expression (Core.LanguageResult.resultType lowered.type)
    checked.catalog.definitions
  deriving Repr

/-- Useful when a caller already knows the complete ambient Core context,
including its globals and administrative binders. Normal entry assembly may
instead use its one final full-body checker. -/
def lowerChecked (fuel : Nat) (checked : Checked) (signatures : ProgramSignatures)
    (lowerChild : ExpressionLowerer) (source : TypedSource) (scope : Scope)
    (context : Core.Context) (id : ExpressionId) (reasonAt : ExpressionId → Core.Word) :
    Except Error (Certified checked context) := do
  let lowered ← lowerWithReasons fuel checked signatures lowerChild source scope id reasonAt
  if accepted : Core.infer? context lowered.expression checked.catalog.definitions =
      some (Core.LanguageResult.resultType lowered.type) then
    pure ⟨lowered, Core.infer_sound accepted⟩
  else
    match source.lookupExpression? id with
    | some node => throw (.unsupportedExpression id node.form)
    | none => throw (.missingExpression id)

theorem construct_hasType {definitions : Core.DataEnvironment} {context : Core.Context}
    {constructor : Core.ConstructorId} {payloadType : Core.Ty} {arguments : Core.Expr}
    (registered : definitions.lookupConstructorPayloadType? constructor = some payloadType)
    (argumentsTyped : Core.HasType context arguments (Core.LanguageResult.resultType payloadType) definitions) :
    Core.HasType context (construct constructor arguments)
      (Core.LanguageResult.resultType (.namedData constructor.owner)) definitions := by
  obtain ⟨definition, owner⟩ := Core.DataEnvironment.lookupConstructorPayloadType?_owner registered
  exact Core.LanguageResult.bind_hasType (.namedData owner) argumentsTyped
    (Core.LanguageResult.success_hasType (.construct registered (.var rfl)))

theorem construct_evaluates {environment : Core.Environment} {before after : Core.Store}
    (constructor : Core.ConstructorId) {arguments : Core.Expr} {payload : Core.Value}
    (evaluated : Core.Evaluates environment before arguments (.inRight .word payload) after) :
    Core.Evaluates environment before (construct constructor arguments)
      (.inRight .word (.constructed constructor payload)) after :=
  Core.LanguageResult.bind_success _ evaluated (.inRight (.construct (.var rfl)))

theorem construct_failure {environment : Core.Environment} {before after : Core.Store}
    (constructor : Core.ConstructorId) {payloadType : Core.Ty} {arguments : Core.Expr} {reason : Core.Word}
    (evaluated : Core.Evaluates environment before arguments (.inLeft payloadType (.word reason)) after) :
    Core.Evaluates environment before (construct constructor arguments)
      (.inLeft (.namedData constructor.owner) (.word reason)) after :=
  Core.LanguageResult.bind_failure _ evaluated

theorem member_hasType {definitions : Core.DataEnvironment} {context : Core.Context}
    {dataType : Core.DataTypeId} {definition : Core.DataDefinition} {result : Core.Ty}
    {branches : List Core.Expr} {base : Core.Expr}
    (registered : definitions.lookupDataType? dataType = some definition)
    (resultWF : result.WellFormed definitions)
    (baseTyped : Core.HasType context base (Core.LanguageResult.resultType (.namedData dataType)) definitions)
    (branchesTyped : Core.BranchesHaveType (.namedData dataType :: context)
      (Core.LanguageResult.resultType result) definition.constructorPayloadTypes branches definitions) :
    Core.HasType context (member dataType result branches base)
      (Core.LanguageResult.resultType result) definitions :=
  Core.LanguageResult.bind_hasType resultWF baseTyped
    (.matchData registered (.sum .word resultWF) (.var rfl) branchesTyped)

theorem member_evaluates {environment : Core.Environment} {before middle after : Core.Store}
    {dataType : Core.DataTypeId} {resultType : Core.Ty} {constructor : Core.ConstructorId}
    {branches : List Core.Expr} {base branch : Core.Expr} {payload result : Core.Value}
    (baseEvaluated : Core.Evaluates environment before base
      (.inRight .word (.constructed constructor payload)) middle)
    (owner : constructor.owner = dataType)
    (selected : branches[constructor.index]? = some branch)
    (branchEvaluated : Core.Evaluates (payload :: .constructed constructor payload :: environment)
      middle branch result after) :
    Core.Evaluates environment before (member dataType resultType branches base) result after :=
  Core.LanguageResult.bind_success _ baseEvaluated
    (.matchData (.var rfl) owner selected branchEvaluated)

theorem readMapping_hasType {definitions : Core.DataEnvironment} {context : Core.Context}
    {layout : Core.OrderedMapping.Layout} {reference : Core.Expr}
    (registered : layout.Registered definitions)
    (referenceTyped : Core.HasType context reference (Core.OptionalCell.referenceType layout.type) definitions) :
    Core.HasType context (readMapping layout reference) (Core.LanguageResult.resultType layout.type) definitions :=
  .letE referenceTyped (.caseE (.loadCell (.var rfl))
    (.letE (.storeCell (.var rfl) (.inRight .unit (Core.OrderedMapping.empty_hasType registered _)))
      (Core.LanguageResult.success_hasType (Core.OrderedMapping.empty_hasType registered _)))
    (Core.LanguageResult.success_hasType (.var rfl)))

theorem readMapping_present {environment : Core.Environment} {before after : Core.Store}
    (layout : Core.OrderedMapping.Layout) {reference : Core.Expr} {location : Core.Location} {mapping : Core.Value}
    (referenceEvaluated : Core.Evaluates environment before reference
      (.cellRef (Core.OptionalCell.cellType layout.type) location) after)
    (present : after.read? location = some (.inRight .unit mapping)) :
    Core.Evaluates environment before (readMapping layout reference) (.inRight .word mapping) after :=
  .letE referenceEvaluated (.caseRight (.loadCell (.var rfl) present) (.inRight (.var rfl)))

theorem readMapping_initializes {environment : Core.Environment} {before middle : Core.Store}
    (layout : Core.OrderedMapping.Layout) {reference : Core.Expr} {location : Core.Location}
    (referenceEvaluated : Core.Evaluates environment before reference
      (.cellRef (Core.OptionalCell.cellType layout.type) location) middle)
    (absent : middle.read? location = some (.inLeft layout.type .unit)) :
    Core.Evaluates environment before (readMapping layout reference)
      (.inRight .word (Core.OrderedMapping.encode layout []))
      (middle.set location (.inRight .unit (Core.OrderedMapping.encode layout []))) := by
  have bound := (List.getElem?_eq_some_iff.mp absent).1
  exact .letE referenceEvaluated (.caseLeft (.loadCell (.var rfl) absent)
    (.letE (.storeCell (.var rfl) absent (.inRight (.construct .unit))
      (by simp [Core.Store.write?, bound, Core.OrderedMapping.encode])) (.inRight (.construct .unit))))

theorem index_hasType {definitions : Core.DataEnvironment} {context : Core.Context}
    {layout : Core.OrderedMapping.Layout} {comparison default base key : Core.Expr} (missing : Core.Word)
    (registered : layout.Registered definitions)
    (comparisonTyped : Core.HasType context comparison layout.comparisonType definitions)
    (defaultTyped : Core.HasType context default (.sum .unit layout.valueType) definitions)
    (baseTyped : Core.HasType context base (Core.LanguageResult.resultType layout.type) definitions)
    (keyTyped : Core.HasType context key (Core.LanguageResult.resultType layout.keyType) definitions) :
    Core.HasType context (index layout comparison default base key missing)
      (Core.LanguageResult.resultType layout.valueType) definitions := by
  apply Core.LanguageResult.bind_hasType registered.valueWellFormed baseTyped
  apply Core.LanguageResult.bind_hasType registered.valueWellFormed
  · simpa [Core.Context.insertAt] using keyTyped.weakenAt (inserted := layout.type) 0
  · apply Core.LanguageResult.bind_hasType registered.valueWellFormed
    · apply Core.OrderedMapping.lookup_hasType registered
      · have outer := comparisonTyped.weakenAt (inserted := layout.type) 0
        simpa [Core.Context.insertAt] using outer.weakenAt (inserted := layout.keyType) 0
      · exact .var rfl
      · exact .var rfl
    · apply Core.HasType.caseE (.var rfl)
      · apply Core.HasType.caseE
        · have first := defaultTyped.weakenAt (inserted := layout.type) 0
          have second := first.weakenAt (inserted := layout.keyType) 0
          have third := second.weakenAt (inserted := layout.lookupResult) 0
          simpa [Core.Context.insertAt] using third.weakenAt (inserted := .unit) 0
        · exact Core.LanguageResult.failure_hasType registered.valueWellFormed .word
        · exact Core.LanguageResult.success_hasType (.var rfl)
      · exact Core.LanguageResult.success_hasType (.var rfl)

theorem index_base_failure {environment : Core.Environment} {before after : Core.Store}
    (layout : Core.OrderedMapping.Layout) {comparison default base key : Core.Expr} (missing reason : Core.Word)
    (failed : Core.Evaluates environment before base (.inLeft layout.type (.word reason)) after) :
    Core.Evaluates environment before (index layout comparison default base key missing)
      (.inLeft layout.valueType (.word reason)) after :=
  Core.LanguageResult.bind_failure _ failed

theorem index_key_failure {environment : Core.Environment} {before middle after : Core.Store}
    (layout : Core.OrderedMapping.Layout) {comparison default base key : Core.Expr} (missing reason : Core.Word)
    {mapping : Core.Value}
    (baseEvaluated : Core.Evaluates environment before base (.inRight .word mapping) middle)
    (keyFailed : Core.Evaluates (mapping :: environment) middle (key.weakenAt 0)
      (.inLeft layout.keyType (.word reason)) after) :
    Core.Evaluates environment before (index layout comparison default base key missing)
      (.inLeft layout.valueType (.word reason)) after :=
  Core.LanguageResult.bind_success _ baseEvaluated (Core.LanguageResult.bind_failure _ keyFailed)

end Solcore.Frontend.SourceCoreDataExpressions
end

section
-- leanmerge: from Solcore.Frontend.SourceCoreGeneralTypes
/-! Authenticated metadata projection for the closed data catalog. This profile
shares function traversal with the existing scalar profile. Binder and place
checks remain separate from source-value authentication at the public boundary. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceCoreGeneralTypes

open SourceInference
abbrev Checked := SourceCoreDataCatalog.Checked
abbrev Scope := SourceCoreBasic.Scope
abbrev Error := SourceCoreBasic.Error

def projectType (checked : Checked) (site : SourceCoreElaboration.ErrorSite)
    (type : TypeSystem.Ty) : Except Error Core.Ty :=
  (checked.project type).map (·.type) |>.mapError
    (fun _ => .typeProjection ⟨site, .unsupportedType type⟩)

def readStatement (checked : Checked) (source : TypedSource) (id : StatementId) :
    Except Error (StatementNode × Core.Ty) := do
  if id.occurrence.owner ≠ source.owner then throw (.ownerMismatch source.owner id.occurrence.owner)
  let node ← match source.lookupStatement? id with
    | some node => pure node
    | none => throw (.missingStatement id)
  pure (node, ← projectType checked (.occurrence id.occurrence) node.type)

def lowerBinder (checked : Checked) (source : TypedSource) (scope : Scope)
    (binder : TypedBinder) : Except Error Core.Ty := do
  if binder.id.owner ≠ source.owner then throw (.ownerMismatch source.owner binder.id.owner)
  unless binder.scheme.quantified.isEmpty do throw (.polymorphicBinding binder.id)
  unless binder.schemeRequirements.isEmpty do throw (.bindingRequirementsPresent binder.id)
  if binder.comptime && !checked.catalog.callableContracts then throw (.comptimeBinding binder.id)
  if scope.any (fun entry => decide (entry.1 = binder.id)) then throw (.duplicateBinding binder.id)
  projectType checked (.binder binder.id) binder.scheme.body

def lowerAssignment (checked : Checked) (source : TypedSource) (scope : Scope)
    (assignment : AssignmentResolution) (operator : Syntax.ValueAssignOp) : Except Error (Nat × Core.Ty) := do
  if operator ≠ .equal then throw (.unsupportedAssignmentOperator operator)
  let binder := assignment.target.root
  if binder.owner ≠ source.owner then throw (.ownerMismatch source.owner binder.owner)
  unless assignment.requirements.isEmpty do throw (.assignmentRequirementsPresent binder)
  unless assignment.target.projections.isEmpty do throw (.projectedAssignment binder)
  let (index, type) ← match SourceCoreLocalCell.lookup? scope binder with
    | some entry => pure entry
    | none => throw (.missingBinding binder)
  let projected ← projectType checked (.binder binder) assignment.target.type
  SourceCoreBasic.ensureType (.binder binder) type projected
  pure (index, type)

def lowerRead (checked : Checked) (source : TypedSource) (scope : Scope) (id : ExpressionId)
    (reason : Core.Word) : Except Error Core.Expr := do
  let (node, type) ← SourceCoreDataExpressions.readExpression checked source id
  let binder ← match node.form with
    | .reference _ (.local binder) => pure binder
    | _ => throw (.unsupportedExpression id node.form)
  if binder.owner ≠ source.owner then throw (.ownerMismatch source.owner binder.owner)
  let (index, payload) ← match SourceCoreLocalCell.lookup? scope binder with
    | some entry => pure entry
    | none => throw (.missingBinding binder)
  SourceCoreBasic.ensureType (.occurrence id.occurrence) type payload
  match SourceCoreDataCatalog.erase node.type with
  | .mapping key value =>
      let key ← projectType checked (.occurrence id.occurrence) key
      let value ← projectType checked (.occurrence id.occurrence) value
      let identity ← match checked.catalog.identity? node.type with
        | some identity => pure identity
        | none => throw (.unsupportedExpression id node.form)
      let layout : Core.OrderedMapping.Layout := ⟨key, value, identity⟩
      unless checked.catalog.definitions[identity.index]? = some layout.definition do
        throw (.unsupportedExpression id node.form)
      pure (SourceCoreDataExpressions.readMapping layout (.var index))
  | _ => pure (Core.OptionalCell.read payload (.var index) reason)

/-- Data leaves recurse through the owning function policy. Scalar leaves use
the established lowering after the shared metadata check. -/
def leafLowerer (checked : Checked) (signatures : ProgramSignatures)
    (child : SourceCoreFunctions.ExpressionLowerer) : SourceCoreFunctions.ExpressionLowerer :=
  fun fuel source scope id reasonAt => do
    let node ← match source.lookupExpression? id with
      | some node => pure node
      | none => throw (.missingExpression id)
    match node.form with
    | .constructor _ _ | .member _ _ _ | .proxy _ | .index _ _ =>
        SourceCoreDataExpressions.lowerWithReasons fuel checked signatures child source scope id reasonAt
    | .tuple elements =>
        let (_, type) ← SourceCoreDataExpressions.readExpression checked source id
        let lowered ← elements.mapM fun element => child fuel source scope element reasonAt
        let packed := SourceCoreCalls.packArguments lowered
        SourceCoreBasic.ensureType (.occurrence id.occurrence) type packed.type
        pure ⟨type, packed.expression⟩
    | _ => SourceCoreBasic.lowerExpression fuel source scope id (reasonAt id)

def policy (checked : Checked) (signatures : ProgramSignatures) : SourceCoreFunctions.Policy := {
  projectType := projectType checked
  readExpression := SourceCoreDataExpressions.readExpression checked
  lowerBinder := lowerBinder checked
  lowerRead := lowerRead checked
  leafLowerer := leafLowerer checked signatures
}

end Solcore.Frontend.SourceCoreGeneralTypes
end
