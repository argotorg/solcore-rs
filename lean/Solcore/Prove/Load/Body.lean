import Solcore.Prove.Load.Catalog
import Solcore.Prove.Load.Assembly
import Solcore.Prove.Load.Statement
import Solcore.Frontend.SourceChecks.Singleton

/-!
# Loading SAIL documents: bodies

A function's body as a `BodyDefinition`: the table of typed nodes, numbered in the order they
are met (a node before its children, so node `k` of the table has occurrence `k`), and the
ledger of evidence, one row for each requirement a node owns. Main declaration: `readBody`.

Locals are numbered after the parameters: parameter `i` is binder `i`, the document's local
`l` is binder `parameters + l`, and each `match` has one more binder after all of them, its
hidden scrutinee.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)
open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem
open Solcore.SourceSemantics

/-! ## Instantiations -/

/-- A function's instantiation at a substitution of its scheme's parameters: its type and
predicates under the substitution, its staging markers as declared. -/
def _root_.Solcore.Frontend.SourceInference.DeclarationInstantiation.ofSubstitution
    (signature : ProgramFunctionSignature) (substitution : ParameterSubstitution) :
    DeclarationInstantiation where
  declaration := signature.id
  parameterSubstitution := substitution
  type := ParameterSubstitution.apply substitution signature.scheme.body
  predicates := signature.scheme.predicates.map (ProgramPredicate.applyParameters substitution)
  parameterComptime := signature.parameterComptime
  returnComptime := signature.returnComptime

/-- The replacements that make the declared type `declared` the type `actual`, added to
`substitution`; none when no replacement does. -/
def matchType : Ty → Ty → ParameterSubstitution → Option ParameterSubstitution
  | .parameter id, actual, substitution =>
      match substitution.lookup? id with
      | some bound => if bound = actual then some substitution else none
      | none => some (substitution ++ [(id, actual)])
  | .application function argument, .application function' argument', substitution =>
      (matchType function function' substitution).bind (matchType argument argument')
  | .function parameter result, .function parameter' result', substitution =>
      (matchType parameter parameter' substitution).bind (matchType result result')
  | .product left right, .product left' right', substitution =>
      (matchType left left' substitution).bind (matchType right right')
  | .mapping key value, .mapping key' value', substitution =>
      (matchType key key' substitution).bind (matchType value value')
  | .proxy inner, .proxy inner', substitution => matchType inner inner' substitution
  | .comptime inner, .comptime inner', substitution => matchType inner inner' substitution
  | declared, actual, substitution => if declared = actual then some substitution else none

/-- A function of the catalog at the type `type` of one use. Its type arguments are the
ones `stated` at the use when the document states them, and otherwise the ones that make
the declared type `type`. -/
def instantiateFunction (signature : ProgramFunctionSignature) (type : Ty)
    (stated : Option (List Ty)) : D DeclarationInstantiation := do
  let parameters := signature.scheme.parameters
  if let some arguments := stated then
    unless arguments.length == parameters.length do
      bad s!"a use of {signature.name} states {arguments.length} type arguments, expected {parameters.length}"
  let found := (matchType signature.scheme.body type []).getD []
  let substitution ← (parameters.zip (List.range parameters.length)).mapM
    fun (parameter, index) =>
      match stated.bind (·[index]?), found.lookup? parameter with
      | some stated, some found =>
          if stated = found then pure (parameter, found)
          else bad s!"a use of {signature.name} states a type argument its type does not have"
      | some stated, none => pure (parameter, stated)
      | none, some found => pure (parameter, found)
      | none, none => refuse "a type argument that the use's type does not determine"
  let instantiation := DeclarationInstantiation.ofSubstitution signature substitution
  unless instantiation.type = type do
    bad s!"a use of {signature.name} at a type that is no instance of its declared type"
  pure instantiation

/-- The arguments of an applied type constructor, in order. -/
def typeArguments : Ty → List Ty
  | .application function argument => typeArguments function ++ [argument]
  | _ => []

/-- A constructor of the catalog at the type `result` of one use. -/
def instantiateConstructor (dataType : ProgramDataSignature) (index : Nat) (result : Ty) :
    D (ProgramDataConstructorSignature × DataConstructorInstantiation) := do
  let arguments := typeArguments result
  unless result = Ty.nominal dataType.id arguments ∧
      arguments.length = dataType.parameters.length do
    bad s!"a constructor of {dataType.name} at a type that is not that adt's"
  let some constructor := dataType.constructors[index]?
    | bad s!"{dataType.name} has no constructor {index}"
  let substitution : ParameterSubstitution := dataType.parameters.zip arguments
  pure (constructor, {
    constructor := constructor.id
    parameterSubstitution := substitution
    payloadTypes := constructor.payloadTypes.map (ParameterSubstitution.apply substitution)
    resultType := result })

/-- The builtin constructor `inl` or `inr` at the sum type `result`: a constructor of the
prelude's sum. -/
def sumConstructor (catalog : Catalog) (name : String) (result : Ty) :
    D (ProgramDataConstructorSignature × DataConstructorInstantiation) := do
  instantiateConstructor (← catalog.dataType sumName) (if name = "inl" then 0 else 1) result

/-- The Lean side's builtin function of a document's name. -/
def builtinFunction : String → Option BuiltinFunctionId
  | "integerAdd" => some .integerAdd
  | "integerSub" => some .integerSub
  | "integerMul" => some .integerMul
  | "integerLt" => some .integerLt
  | "integerEq" => some .integerEq
  | "wordFromInteger" => some .wordFromInteger
  | "wordToInteger" => some .wordToInteger
  | _ => none

/-- The magnitude of a literal's spelling: decimal digits, after a `-` for a negative literal.
The form keeps the spelling, so its sign is read where the literal is evaluated. -/
def literalValue (spelling : String) : D Nat :=
  match literalMagnitude? (.decimal spelling) with
  | some value => pure value
  | none => refuse "a literal that is not written in decimal"

/-! ## The state of a body's reading -/

/-- What a body's reading knows of its function. -/
structure BodyContext where
  catalog : Catalog
  /-- The body's owner: the function, or the impl for a method. -/
  owner : Resolved.DeclarationId
  /-- The number of the function's parameters. -/
  parameters : Nat
  returnType : Ty
  variables : Variables
  /-- The assumptions in scope, which `{given: i}` names by position. -/
  assumptions : Array ProgramPredicate
  /-- The fuel of a type's or of evidence's reading. -/
  fuel : Nat
  profile : SourceProfile := .compiler
  /-- The values of the labels evaluated so far, by their pattern's document text, or why a label
  has none. -/
  labels : Std.HashMap String (Except String SourceSemantics.Dynamic.Value) := {}

/-- A literal pattern at a program's type, as the loader asks for its label's value: its
`fromInteger` at `type` on `spelling`, selected with `evidence` in a body of `owner`. -/
structure LabelRequest where
  key : String
  owner : Resolved.DeclarationId
  spelling : String
  type : Ty
  literal : IntegerLiteralResolution
  evidence : PredicateEvidence

/-- A label read with its value's pattern. -/
structure LabelUse extends LabelRequest where
  pattern : List MatchPatternInstruction

/-- An expression literal at a closed program type read with its constant. -/
structure ConstantUse extends LabelRequest where
  constant : ConstantValue

/-- The labels and literal constants of a body: those that wait for a value, and those read with
one. -/
structure BodyLabels where
  requests : Array LabelRequest := #[]
  uses : Array LabelUse := #[]
  constants : Array ConstantUse := #[]

structure BodyState where
  nodes : Array Node := #[]
  ledger : Array SolvedRequirement := #[]
  statementFacts : Std.HashMap Nat StatementFacts := {}
  /-- Exclusive node counts after each outer SAIL statement, including expanded sugar. -/
  statementEnds : Array Nat := #[]
  /-- The types of the source binders in the current lexical scope. -/
  types : Std.HashMap Nat Ty := {}
  /-- Written variable names visible to an inline assembly function declaration. -/
  sourceNames : List String := []
  /-- One more than the greatest local the document names. -/
  locals : Nat := 0
  /-- The number of `match` statements met. -/
  matchCount : Nat := 0
  labels : BodyLabels := {}

abbrev B := StateT BodyState D

/-- Nodes, fresh indices and ledger rows persist when control leaves a lexical scope. -/
def withLocalScope {α : Type} (read : B α) : B α := do
  let outer ← get
  let result ← read
  modify fun state => { state with types := outer.types, sourceNames := outer.sourceNames }
  return result

namespace BodyContext

def type (context : BodyContext) (json : Json) : D Ty :=
  readType context.catalog context.variables context.fuel json

/-- The type a node states. -/
def nodeType (context : BodyContext) (json : Json) : D Ty := do
  context.type (← field json "ty")

def expressionId (context : BodyContext) (index : Nat) : ExpressionId :=
  ⟨⟨context.owner, index⟩⟩

def statementId (context : BodyContext) (index : Nat) : StatementId :=
  ⟨⟨context.owner, index⟩⟩

end BodyContext

/-- Take the next place of the node table, to be filled once the node's children are
read. -/
def reserve (context : BodyContext) : B Nat :=
  modifyGet fun state =>
    (state.nodes.size, { state with
      nodes := state.nodes.push (.statement {
        id := context.statementId state.nodes.size
        span := emptySpan
        type := Ty.unit
        form := .breakStmt }) })

def placeExpression (context : BodyContext) (index : Nat) (type : Ty) (form : ExpressionForm)
    (requirements : List RequirementId := []) : B ExpressionId := do
  let id := context.expressionId index
  modify fun state => { state with
    nodes := state.nodes.setIfInBounds index
      (.expression { id, span := emptySpan, type, form, requirements }) }
  pure id

def placeStatement (context : BodyContext) (index : Nat) (form : StatementForm) :
    B (List StatementId) := do
  let id := context.statementId index
  let state ← get
  let expressionType := fun (e : ExpressionId) => do
    let .expression n ← state.nodes[e.occurrence.index]? | none
    return n.type
  let some facts := statementFacts? context.returnType expressionType
      (fun s => state.statementFacts[s.occurrence.index]?) form
    | bad s!"missing statement or branch facts at occurrence {index}"
  set { state with
    statementFacts := state.statementFacts.insert index facts
    nodes := state.nodes.setIfInBounds index
      (.statement { id, span := emptySpan, type := facts.type, form }) }
  pure [id]

/-- Add a row to the ledger. -/
def addRow (predicate : ProgramPredicate) (evidence : PredicateEvidence) : B RequirementId :=
  modifyGet fun state =>
    let id : RequirementId := ⟨state.ledger.size⟩
    (id, { state with ledger := state.ledger.push { id, predicate, evidence } })

/-- The binder of the document's local `index`. -/
def localBinder (context : BodyContext) (index : Nat) : B Resolved.LocalId := do
  modify fun state => { state with locals := max state.locals (index + 1) }
  pure ⟨context.owner, context.parameters + index⟩

/-- Declare the document's local `index` at `type`. -/
def declareLocal (context : BodyContext) (index : Nat) (name : String) (type : Ty)
    (comptimeLocal : Bool := false) : B TypedBinder := do
  let id ← localBinder context index
  modify fun state => { state with types := state.types.insert id.binderIndex type, sourceNames := name :: state.sourceNames }
  pure { id, name, scheme := .mono type, comptimeLocal }

/-- The place an assignment writes: a local or a parameter, at its declared type. -/
def readPlace (context : BodyContext) (json : Json) : B AssignmentResolution := do
  let root : Resolved.LocalId ←
    match field? json "local", field? json "param" with
    | some index, _ => do localBinder context (← ofJson index.getNat?)
    | none, some index => do pure ⟨context.owner, ← ofJson index.getNat?⟩
    | none, none => bad "an assignment names neither a local nor a parameter"
  let some type := (← get).types[root.binderIndex]?
    | bad "an assignment to a binder that is not declared"
  pure { target := { root, projections := [], type } }

/-- Elaborate a missing initializer before the local enters scope. -/
def onlyValue (context : BodyContext) (typeJson : Json) (type : Ty) (comptimeLocal := false) :
    B (Option ExpressionId) := do
  if context.profile == .fullSource && (comptimeLocal || isComptime typeJson) then
    refuse "SC0409: comptime local has no initializer"
  if context.profile == .compiler && type == .unit then return none
  let declaration ← (field? ((field? typeJson "comptime").getD typeJson) "adt").mapM fun name => do
    context.catalog.dataType (← ofJson name.getStr?)
  let form ← match SourceChecks.Singleton.initializer type (fun _ => declaration) with
    | .ok form => pure form
    | .error why => bad why
  form.mapM fun f => do placeExpression context (← reserve context) type f

/-- The row of a literal at `type`: the builtin `Int` there, proved by the builtin at `word`
and `integer` and by `via` elsewhere. -/
def literalRow (context : BodyContext) (type : Ty) (via : Option Json) : B RequirementId := do
  let predicate := ProgramSignatures.builtinIntPredicate type
  match via with
  | some via =>
      let (goal, evidence) ← readRowEvidence context.catalog context.variables
        context.assumptions context.fuel via
      unless goal = predicate do
        bad "a literal's evidence does not prove the builtin Int at the literal's type"
      addRow predicate evidence
  | none =>
      if type = Ty.word then
        addRow predicate (.implementation (.byImpl predicate (.builtin .intWord) []))
      else if type = Ty.integer then
        addRow predicate (.implementation (.byImpl predicate (.builtin .intInteger) []))
      else
        refuse "a literal without evidence at a type that is neither word nor integer"

/-- The rows of a use of a function: one for each predicate of its closed list, in order.
The use states evidence of the written ones; an added one's is taken from the evidence of
the one it is a superclass of. -/
def functionRows (context : BodyContext) (name : String) (signature : ProgramFunctionSignature)
    (instantiation : DeclarationInstantiation) (evidence : List Json) :
    B (List RequirementId) := do
  unless evidence.length = signature.declaredPredicates.length do
    bad s!"a use of {name} has {evidence.length} pieces of evidence"
  let written ← (evidence.mapM fun json => do
    pure (← readEvidence context.catalog context.variables context.assumptions
      context.fuel json).2 : D (List TypedTraitResolution.Evidence))
  let closed ← context.catalog.closeEvidence signature.scheme.predicates written
  unless closed.map (·.goal) = instantiation.predicates do
    bad s!"a use of {name} has evidence that does not prove its assumptions in order"
  closed.mapM fun evidence => addRow evidence.goal (rowEvidence evidence)

/-- The type arguments a `fn` node states, when it states them. -/
def statedTypeArguments (context : BodyContext) (json : Json) : D (Option (List Ty)) :=
  match field? json "tyArgs" with
  | none => pure none
  | some arguments => do
      return some (← (← ofJson arguments.getArr?).toList.mapM context.type)

/-! ## Patterns -/

/-- A pattern read: as a match arm's root, and as the instructions it adds to an enclosing
pattern's. -/
structure PatternParts where
  source : MatchPatternSource
  type : Ty
  resolution : MatchPatternResolution
  instructions : List MatchPatternInstruction
  requirements : List RequirementId

def PatternParts.typed (parts : PatternParts) : TypedMatchPattern := {
  source := parts.source
  type := parts.type
  resolution := parts.resolution
  requirements := parts.requirements }

/-- Several patterns as the pattern of the tuple of what they match. -/
def tuplePattern (elements : List PatternParts) (type : Ty) : PatternParts :=
  let instructions := elements.flatMap (·.instructions)
  { source := .tuple emptySpan elements.length
    type
    resolution := .tuple instructions
    instructions := .tuple elements.length :: instructions
    requirements := elements.flatMap (·.requirements) }

/-- A constructor's pattern over the patterns of its fields. -/
def constructorPattern (constructor : ProgramDataConstructorSignature)
    (instantiation : DataConstructorInstantiation) (arguments : List PatternParts) (type : Ty) :
    D PatternParts := do
  unless arguments.length = constructor.payloadTypes.length do
    bad s!"a pattern of {constructor.name} has {arguments.length} arguments"
  let instructions := arguments.flatMap (·.instructions)
  pure {
    source := .constructor emptySpan none [] constructor.name arguments.length
    type
    resolution := .constructor instantiation instructions
    instructions := .constructor instantiation arguments.length :: instructions
    requirements := arguments.flatMap (·.requirements) }

/-- A label's requirement: the one row of its selection's context (`Dynamic.labelContext`), not a
row of its body's ledger. -/
def labelRequirement : RequirementId := ⟨0⟩

/-- The structural pattern of a label's value at `type`: instructions that match exactly the value,
and the ledger rows of its word and integer leaves. -/
def valuePattern (context : BodyContext) :
    Nat → Ty → SourceSemantics.Dynamic.Value → B (List MatchPatternInstruction × List RequirementId)
  | 0, _, _ => refuse "its value is nested too deep"
  | fuel + 1, type, value => do
      let leaf (spelling : String) (rawValue : Nat) :
          B (List MatchPatternInstruction × List RequirementId) := do
        let requirement ← literalRow context type none
        pure ([.integerLiteral (.decimal spelling) { rawValue, targetType := type, requirement }],
          [requirement])
      match value with
      | .word word =>
          if type = Ty.word then leaf (toString word.val) word.val
          else refuse "its value has a word at a type that is not word"
      | .integer integer =>
          if type = Ty.integer then leaf (toString integer) integer.natAbs
          else refuse "its value has an integer at a type that is not integer"
      | .bool value =>
          if type = Ty.bool then pure ([.boolLiteral value], [])
          else refuse "its value has a bool at a type that is not bool"
      | .unit =>
          if type = Ty.unit then pure ([.tuple 0], [])
          else refuse "its value has a unit at a type that is not unit"
      | .product left right =>
          match type with
          | .product leftType rightType => do
              let (leftPattern, leftRows) ← valuePattern context fuel leftType left
              let (rightPattern, rightRows) ← valuePattern context fuel rightType right
              pure (.tuple 2 :: leftPattern ++ rightPattern, leftRows ++ rightRows)
          | _ => refuse "its value has a pair at a type that is not a pair"
      | .constructed instantiation arguments => do
          unless instantiation.resultType = type ∧
              arguments.length = instantiation.payloadTypes.length do
            refuse "its value is a constructor at another type"
          let children ← (instantiation.payloadTypes.zip arguments).mapM fun (field, argument) =>
            valuePattern context fuel field argument
          pure (.constructor instantiation arguments.length :: children.flatMap (·.1),
            children.flatMap (·.2))
      | _ => refuse "its value is no pattern value: no constructor, pair, word, integer or bool"

/-- How a label is named in a refusal: its spelling and its type's name in the document. -/
def labelName (json : Json) (spelling : String) : String :=
  let type := (field? json "ty").getD Json.null
  let name := match (field? type "adt").bind fun name => name.getStr?.toOption with
    | some name => name
    | none => if (field? type "var").isSome then "a type parameter" else type.compress
  s!"the label {spelling} at {name}"

/-- How a match's scrutinee type is named in a refusal: each scrutinee's type's name in the
document. -/
def matchTypeName (scrutinees : List Json) : String :=
  let name (json : Json) : String :=
    let type := (field? json "ty").getD Json.null
    match (field? type "adt").bind fun name => name.getStr?.toOption with
    | some name => name
    | none => if (field? type "var").isSome then "a type parameter" else type.compress
  match scrutinees with
  | [scrutinee] => name scrutinee
  | scrutinees => "(" ++ ", ".intercalate (scrutinees.map name) ++ ")"

/-- Whether a match's arms cover its scrutinee's type, by the frontend's decision
(`Detail.coversMatchCases`, what `MatchExhaustive.covered` decides), with the catalog's data types
as the signatures it reads and no inference variable left. -/
def labelMatchCovers (catalog : Catalog) (owner : Resolved.DeclarationId) (scrutineeType : Ty)
    (cases : List TypedMatchCase) : Bool :=
  let inference : SourceInference.Context := {
    environment := { modules := [], declarations := [] }
    signatures := {
      functions := []
      implRules := []
      traits := []
      implementations := []
      dataTypes := catalog.dataTypes.toList.map (·.2) }
    scope := { currentModule := owner.moduleId, genericOwner := owner, genericParameters := [] } }
  let state : SourceInference.State := {
    owner := owner
    inference := .initial
    locals := []
    inputs := []
    localBinders := []
    nextLocal := 0 }
  SourceInference.Detail.coversMatchCases inference state scrutineeType cases

/-- Why a body with a label waits: the label has no value yet. -/
def pendingLabelReason : String := "a literal pattern at a program's type waits for its label's value"

/-- Whether a type mentions a type parameter of its body. A literal there runs its `fromInteger`
at run time, through the caller's dictionary, and has no constant. -/
def mentionsParameter : TypeSystem.Ty → Bool
  | .parameter _ => true
  | .application left right | .function left right | .product left right
  | .mapping left right => mentionsParameter left || mentionsParameter right
  | .proxy inner | .comptime inner => mentionsParameter inner
  | .variable _ | .constructor _ | .error => false

/-- An expression literal at a closed program type: its resolution with the constant its
`fromInteger` gave, asked for when it has none yet. A literal whose `fromInteger` has no constant
value leaves its body out with the reason. -/
def literalConstant (context : BodyContext) (json : Json) (spelling : String)
    (literal : IntegerLiteralResolution) (evidence : PredicateEvidence) :
    B IntegerLiteralResolution := do
  let name := (labelName json spelling).replace "the label " "the literal "
  let request : LabelRequest :=
    { key := json.compress, owner := context.owner, spelling, type := literal.targetType,
      literal, evidence }
  match context.labels[request.key]? with
  | none =>
      modify fun state => { state with labels.requests := state.labels.requests.push request }
      pure literal
  | some (.error reason) => refuse s!"{name}: {reason}"
  | some (.ok value) =>
      match SourceSemantics.Dynamic.valueConstant? value with
      | none => refuse s!"{name}: its fromInteger's value is no constant (it holds a closure, a location, a string or a mapping)"
      | some constant =>
          let literal := { literal with constant := some constant }
          modify fun state => { state with
            labels.constants := state.labels.constants.push { request with literal, constant } }
          pure literal

def readPattern (context : BodyContext) : Nat → Json → B PatternParts
  | 0, _ => bad "a pattern is nested too deep"
  | fuel + 1, json => do
      let type ← context.nodeType json
      match ← kind json with
      | "wild" =>
          pure {
            source := .wildcard emptySpan emptySpan
            type
            resolution := .wildcard
            instructions := [.wildcard]
            requirements := [] }
      | "var" =>
          let name ← stringField json "name"
          let binder ← declareLocal context (← natField json "local") name type
          pure {
            source := .binder emptySpan name
            type
            resolution := .binder binder
            instructions := [.binder binder]
            requirements := [] }
      | "lit" =>
          let spelling ← stringField json "int"
          let rawValue ← literalValue spelling
          if let some via := field? json "via" then
            let name := labelName json spelling
            if (field? via "given").isSome then
              refuse s!"{name}: its value depends on the type argument, so it is no compile-time constant"
            let predicate := ProgramSignatures.builtinIntPredicate type
            let (goal, evidence) ← readRowEvidence context.catalog context.variables
              context.assumptions context.fuel via
            unless goal = predicate do
              bad s!"{name}: its evidence does not prove the builtin Int at its type"
            let literal : IntegerLiteralResolution :=
              { rawValue, targetType := type, requirement := labelRequirement }
            let request : LabelRequest :=
              { key := json.compress, owner := context.owner, spelling, type, literal, evidence }
            let (pattern, requirements) ← match context.labels[request.key]? with
              | none =>
                  modify fun state => { state with labels.requests := state.labels.requests.push request }
                  pure ([], [])
              | some (.error reason) => refuse s!"{name}: {reason}"
              | some (.ok value) =>
                  tryCatch (valuePattern context fuel type value) fun
                    | .form reason => refuse s!"{name}: {reason}"
                    | error => throw error
            modify fun state =>
              { state with labels.uses := state.labels.uses.push { request with pattern } }
            return {
              source := .integerLiteral emptySpan ⟨emptySpan, .decimal spelling⟩
              type
              resolution := .integerLiteralVia (.decimal spelling) literal pattern
              instructions := pattern
              requirements }
          let requirement ← literalRow context type none
          let resolution : IntegerLiteralResolution := { rawValue, targetType := type, requirement }
          pure {
            source := .integerLiteral emptySpan ⟨emptySpan, .decimal spelling⟩
            type
            resolution := .integerLiteral (.decimal spelling) resolution
            instructions := [.integerLiteral (.decimal spelling) resolution]
            requirements := [requirement] }
      | "ctor" =>
          let dataType ← context.catalog.dataType (← stringField json "adt")
          let (constructor, instantiation) ←
            instantiateConstructor dataType (← natField json "index") type
          let arguments ← (← listField json "args").mapM fun argument =>
            readPattern context fuel argument
          constructorPattern constructor instantiation arguments type
      | "builtinCtor" =>
          let arguments ← (← listField json "args").mapM fun argument =>
            readPattern context fuel argument
          match ← stringField json "name", arguments with
          | "pair", [_, _] => pure (tuplePattern arguments type)
          | "unit", [] => pure (tuplePattern [] type)
          | "true", [] =>
              pure {
                source := .binder emptySpan (boolPatternSpelling true)
                type
                resolution := .boolLiteral true
                instructions := [.boolLiteral true]
                requirements := [] }
          | "false", [] =>
              pure {
                source := .binder emptySpan (boolPatternSpelling false)
                type
                resolution := .boolLiteral false
                instructions := [.boolLiteral false]
                requirements := [] }
          | name, _ =>
              if name = "inl" ∨ name = "inr" then
                let (constructor, instantiation) ← sumConstructor context.catalog name type
                constructorPattern constructor instantiation arguments type
              else
                bad s!"no builtin constructor pattern is {name} of {arguments.length}"
      | other => bad s!"no pattern is of kind {other}"

/-! ## Expressions and statements -/

/-- Materialize a string through std's actual one-word memory constructor. -/
def placeMemoryString (context : BodyContext) (target : Ty) (operand : B ExpressionId) :
    B ExpressionId := do
  let some memory := context.catalog.dataTypes[stdMemoryName]?
    | bad "builtin Str needs std's memory<string> constructor at this result type"
  unless memory.id.moduleId.library = .standard ∧ target = Ty.nominal memory.id [Ty.string] do
    bad "builtin Str requires a string or std memory<string> result"
  let (ctor, inst) ← instantiateConstructor memory 0 target
  unless memory.constructors.length = 1 ∧ ctor.name = "memory" ∧ inst.payloadTypes = [Ty.word] do
    bad s!"builtin Str requires {stdMemoryName} to have one constructor memory(word)"
  let outer ← reserve context
  let alloc ← reserve context
  let pointer ← placeExpression context alloc Ty.word (.stringPrim .allocWord [← operand])
  placeExpression context outer target (.constructor inst [pointer])

/-- The conversion selected by a literal's `via` or an explicit `Str.fromString`.
Read its operand once, after reserving any enclosing nodes. -/
def readStringConversion (context : BodyContext) (target : Ty) (via : Option Json)
    (operand : B ExpressionId) : B ExpressionId := do
  let some via := via
    | if target = Ty.string then operand else bad "a string conversion without Str evidence"
  let trait ← context.catalog.preludeTraitId "Str"
  let expected : ProgramPredicate := { trait := .declaration trait, subject := target, arguments := [] }
  let tags := ["builtin", "impl", "given", "super", "derived"]
  unless (tags.countP fun tag => (field? via tag).isSome) = 1 do
    bad "a string conversion must select one piece of Str evidence"
  if let some builtin := field? via "builtin" then
    let statedTrait ← field builtin "trait"
    unless statedTrait == .str strName || field? statedTrait "builtin" == some (.str "Str") do
      bad "builtin string conversion evidence must name Str"
    let goal ← readPredicate context.catalog context.variables context.fuel builtin
    unless goal = expected do
      bad "builtin string conversion evidence must prove Str at its result type"
    if target = Ty.string then return ← operand
    return ← placeMemoryString context target operand
  let (goal, evidence) ← readRowEvidence context.catalog context.variables context.assumptions
    context.fuel via
  unless goal = expected do bad "string conversion evidence must prove Str at its result type"
  let index ← reserve context
  let row ← addRow goal evidence
  placeExpression context index target (.methodCall trait "fromString" [] [← operand]) [row]

/-- Decode the writer's JSON string as UTF-8 bytes before applying its conversion. -/
def readStringLiteral (context : BodyContext) (json : Json) : B ExpressionId := do
  let value ← stringField json "value"
  readStringConversion context (← context.nodeType json) (field? json "via") do
    placeExpression context (← reserve context) Ty.string (.stringPrim (.literal value.toUTF8.toList) [])

mutual

def readExpression (context : BodyContext) : Nat → Json → B ExpressionId
  | 0, _ => bad "a body is nested too deep"
  | fuel + 1, json => do
      match ← kind json with
      | "sugar" => readExpression context fuel (← field json "means")
      | "annot" => readExpression context fuel (← field json "e")
      | "call" => readCall context fuel json
      | "local" =>
          let binder ← localBinder context (← natField json "local")
          placeExpression context (← reserve context) (← context.nodeType json)
            (.reference (← stringField json "name") (.local binder))
      | "param" =>
          placeExpression context (← reserve context) (← context.nodeType json)
            (.reference (← stringField json "name")
              (.local ⟨context.owner, ← natField json "index"⟩))
      | "lit" =>
          let type ← context.nodeType json
          let spelling ← stringField json "int"
          let rawValue ← literalValue spelling
          let via := field? json "via"
          let index ← reserve context
          let resolution ← match via with
            | some via =>
                let predicate := ProgramSignatures.builtinIntPredicate type
                let (goal, evidence) ← readRowEvidence context.catalog context.variables
                  context.assumptions context.fuel via
                unless goal = predicate do
                  bad "a literal's evidence does not prove the builtin Int at the literal's type"
                let requirement ← addRow predicate evidence
                let literal : IntegerLiteralResolution :=
                  { rawValue, targetType := type, requirement }
                if literal.madeByFromInteger && !mentionsParameter type then
                  literalConstant context json spelling literal evidence
                else pure literal
            | none =>
                let requirement ← literalRow context type none
                pure { rawValue, targetType := type, requirement }
          placeExpression context index type
            (if via.isSome then .fromIntegerLiteral (.decimal spelling) resolution
              else .integerLiteral (.decimal spelling) resolution)
            [resolution.requirement]
      | "fn" =>
          let name ← stringField json "name"
          let signature ← context.catalog.function name
          let type ← context.nodeType json
          let instantiation ← instantiateFunction signature type
            (← statedTypeArguments context json)
          let rows ← functionRows context name signature instantiation
            (← listField json "evidence")
          placeExpression context (← reserve context) type
            (.reference signature.name (.declaration instantiation)) rows
      | "ctor" =>
          let type ← context.nodeType json
          let dataType ← context.catalog.dataType (← stringField json "adt")
          let (constructor, instantiation) ←
            instantiateConstructor dataType (← natField json "index") type
          unless constructor.payloadTypes.isEmpty do
            refuse "a constructor with fields as a value"
          placeExpression context (← reserve context) type (.constructor instantiation [])
      | "builtinCtor" =>
          let type ← context.nodeType json
          match ← stringField json "name" with
          | "unit" => placeExpression context (← reserve context) type (.tuple [])
          | "true" =>
              placeExpression context (← reserve context) type
                (.reference (boolPatternSpelling true) (.builtinBoolean true))
          | "false" =>
              placeExpression context (← reserve context) type
                (.reference (boolPatternSpelling false) (.builtinBoolean false))
          | name => refuse s!"the builtin constructor {name} as a value"
      | "if" =>
          let index ← reserve context
          let condition ← readExpression context fuel (← field json "cond")
          let thenBranch ← readExpression context fuel (← field json "then")
          let elseBranch ← readExpression context fuel (← field json "else")
          placeExpression context index (← context.nodeType json)
            (.conditional condition thenBranch elseBranch)
      | "str" => readStringLiteral context json
      | "method" => refuse "a method that is not called"
      | "builtin" => refuse "a builtin function that is not called"
      | "lambda" => withLocalScope do
          let index ← reserve context
          let type ← context.nodeType json
          let result ← context.type (← field json "ret")
          let fn ← field (← field json "ty") "fn"
          let declared ← ((← listField fn "params").mapM context.type : D (List Ty))
          let binders ← (← listField json "params").mapM fun p => do
            let ty ← field p "ty"
            let binder ← declareLocal context (← natField p "local") (← stringField p "name") (← context.type ty)
            return {binder with comptime := isComptime ty}
          unless declared == binders.map (·.scheme.body) && type == .function (Ty.productMany declared) result do
            bad "lambda parameters or return type differ from the callable signature"
          let statements ← readStatements {context with returnType := result} fuel (← listField json "body")
          placeExpression context index type (.lambda binders result statements)
      | "project" =>
          -- A struct's field read: the member at the field's position.
          let index ← reserve context
          let type ← context.nodeType json
          let baseJson ← field json "base"
          let adtName ← stringField json "adt"
          let dataType ← context.catalog.dataType adtName
          unless dataType.constructors.length = 1 do
            refuse "a field of a data type that does not have exactly one constructor"
          unless (← natField json "ctor") = 0 do
            bad s!"a field of a constructor of {adtName} that is not its only one"
          let position ← natField json "field"
          let (_, instantiation) ←
            instantiateConstructor dataType 0 (← context.nodeType baseJson)
          unless instantiation.payloadTypes[position]? = some type do
            bad s!"field {position} of {adtName} is read at a type that is not the field's"
          let base ← readExpression context fuel baseJson
          let name := ((context.catalog.fieldNames[adtName]?).bind (·[position]?)).getD
            (toString position)
          placeExpression context index type (.member base name position)
      | other => bad s!"no expression is of kind {other}"

/-- A call, by what its callee is. -/
def readCall (context : BodyContext) : Nat → Json → B ExpressionId
  | 0, _ => bad "a body is nested too deep"
  | fuel + 1, json => do
      let callee ← field json "callee"
      let type ← context.nodeType json
      let arguments ← listField json "args"
      let calleeKind ← kind callee
      if calleeKind == "builtin" && field? callee "name" == some (.str "Str.fromString") then
        let [arg] := arguments | bad "Str.fromString expects one string operand"
        unless (field? json "invoke").isNone ∧
            (← context.nodeType callee) = Ty.function Ty.string type do
          bad "Str.fromString must have type string → the conversion's result type"
        unless (← context.nodeType arg) = Ty.string do bad "Str.fromString expects a string operand"
        let evidence ← field callee "evidence"
        return ← readStringConversion context type (some evidence) do
          let id ← readExpression context fuel arg
          let some (.expression node) := (← get).nodes[id.occurrence.index]?
            | bad "missing string operand"
          unless node.type = Ty.string do bad "Str.fromString expects a string operand"
          if let .reference _ (.local binder) := node.form then
            unless (← get).types[binder.binderIndex]? = some Ty.string do
              bad "Str.fromString's operand binder must be declared at string"
          pure id
      let index ← reserve context
      if let some invoke := field? json "invoke" then
        -- The method `invoke` of the prelude's `invokable`: the callee is its receiver, at
        -- the type the evidence is of, and the one argument is the packed one.
        let some (_, trait) := context.catalog.ids[invokableName]?
          | refuse "a call through invokable, with no prelude under the library"
        let (goal, evidence) ← readRowEvidence context.catalog context.variables
          context.assumptions context.fuel invoke
        unless goal.trait = .declaration trait do
          bad "a call through invokable has evidence of another trait"
        unless goal.arguments[1]? = some type do
          bad "a call through invokable at a type that is not the evidence's result"
        if let some builtin := field? invoke "builtin" then
          let fn ← field (← field builtin "main") "fn"
          let arity := (← listField fn "params").length
          unless arguments.length == arity do
            bad s!"invokable expects {arity} arguments, got {arguments.length}"
        let argumentTypes ← (arguments.mapM context.nodeType : D (List Ty))
        let packed := Ty.productMany argumentTypes
        unless goal.arguments[0]? == some packed do
          bad "invokable argument types do not match the selected dictionary"
        let row ← addRow goal evidence
        let declared (binder : Nat) : B Unit := do
          unless (← get).types[binder]? = some goal.subject do
            bad "a call through invokable whose callee is not declared at the evidence's type"
        let receiver ← match ← kind callee with
          | "local" => do
              let binder ← localBinder context (← natField callee "local")
              declared binder.binderIndex
              placeExpression context (← reserve context) goal.subject
                (.reference (← stringField callee "name") (.local binder))
          | "param" => do
              let binder ← natField callee "index"
              declared binder
              placeExpression context (← reserve context) goal.subject
                (.reference (← stringField callee "name") (.local ⟨context.owner, binder⟩))
          | _ => do
              unless (← context.nodeType callee) = goal.subject do
                refuse "a call through invokable of a callee that is no local or parameter"
              readExpression context fuel callee
        let argumentId ← match arguments with
          | [argument] => readExpression context fuel argument
          | _ => do
            let tuple ← reserve context
            let ids ← arguments.mapM (readExpression context fuel)
            placeExpression context tuple packed (.tuple ids)
        return ← placeExpression context index type
          (.methodCall trait "invoke" [] [receiver, argumentId]) [row]
      match calleeKind with
      | "fn" =>
          let name ← stringField callee "name"
          let signature ← context.catalog.function name
          let calleeType ← context.nodeType callee
          let instantiation ← instantiateFunction signature calleeType
            (← statedTypeArguments context callee)
          let rows ← functionRows context name signature instantiation
            (← listField callee "evidence")
          let calleeId ← placeExpression context (← reserve context) calleeType
            (.reference signature.name (.declaration instantiation))
          let argumentIds ← arguments.mapM fun argument =>
            readExpression context fuel argument
          placeExpression context index type
            (.call calleeId argumentIds (.declaration instantiation)) rows
      | "method" =>
          let traitJson ← field callee "trait"
          let .ok traitName := traitJson.getStr?
            | refuse "a method of a builtin trait"
          let trait ← context.catalog.trait traitName
          let methodName ← stringField callee "method"
          unless trait.methods.any (·.name = methodName) do
            bad s!"the trait {traitName} has no method {methodName}"
          let (goal, evidence) ← readRowEvidence context.catalog context.variables
            context.assumptions context.fuel (← field callee "evidence")
          unless goal.trait = .declaration trait.id do
            bad s!"a call of {traitName}.{methodName} has evidence of another trait"
          let row ← addRow goal evidence
          -- The method's own assumptions at the call's trait arguments, closed: a row each
          -- after the primary one, from the call's `own` evidence and its superclasses.
          let some method := trait.methods.find? (·.name = methodName)
            | bad s!"the trait {traitName} has no method {methodName}"
          let substitution := trait.parameters.zip (goal.subject :: goal.arguments)
          -- The method at the evidence's types is of the call's argument and result types.
          let argumentTypes ← (arguments.mapM context.nodeType : D (List Ty))
          unless method.parameters.map (ParameterSubstitution.apply substitution ·.type) = argumentTypes ∧
              method.returnTypes.map (ParameterSubstitution.apply substitution) = [type] do
            bad s!"a call of {traitName}.{methodName} is not of the method's types at its evidence's"
          let closed := method.wherePredicates.map (ProgramPredicate.applyParameters substitution)
          let written ← (← listField callee "own").mapM fun own =>
            readEvidence context.catalog context.variables context.assumptions context.fuel own
          unless written.map (·.1) = method.declaredWherePredicates.map
              (ProgramPredicate.applyParameters substitution) do
            bad s!"a call of {traitName}.{methodName} has evidence of other assumptions"
          let ownEvidence ← context.catalog.closeEvidence closed (written.map (·.2))
          let ownRows ← (closed.zip ownEvidence).mapM fun (predicate, evidence) =>
            addRow predicate (rowEvidence evidence)
          let argumentIds ← arguments.mapM fun argument =>
            readExpression context fuel argument
          placeExpression context index type
            (.methodCall trait.id methodName [] argumentIds) (row :: ownRows)
      | "ctor" =>
          let dataType ← context.catalog.dataType (← stringField callee "adt")
          let (constructor, instantiation) ←
            instantiateConstructor dataType (← natField callee "index") type
          unless arguments.length = constructor.payloadTypes.length do
            bad s!"the constructor {constructor.name} is given {arguments.length} arguments"
          let argumentIds ← arguments.mapM fun argument =>
            readExpression context fuel argument
          placeExpression context index type (.constructor instantiation argumentIds)
      | "builtinCtor" =>
          match ← stringField callee "name", arguments with
          | "pair", [_, _] =>
              let argumentIds ← arguments.mapM fun argument =>
                readExpression context fuel argument
              placeExpression context index type (.tuple argumentIds)
          | name, _ =>
              if (name = "inl" ∨ name = "inr") ∧ arguments.length = 1 then
                let (_, instantiation) ← sumConstructor context.catalog name type
                let argumentIds ← arguments.mapM fun argument =>
                  readExpression context fuel argument
                placeExpression context index type (.constructor instantiation argumentIds)
              else
                refuse s!"the builtin constructor {name} applied"
      | "builtin" =>
          let name ← stringField callee "name"
          if name == "primAddWord" then
            let [lhs, rhs] := arguments | bad "primAddWord expects two words"
            unless type == .word && (← context.nodeType lhs) == .word && (← context.nodeType rhs) == .word &&
                (← context.nodeType callee) == .function (.product .word .word) .word do
              bad "primAddWord expects (word, word) → word"
            let left ← readExpression context fuel lhs
            let right ← readExpression context fuel rhs
            return ← placeExpression context index .word (.binary left .add right)
          if name == "Int.fromInteger" then
            -- The builtin `Int`'s `fromInteger` at the call's type, its operand's `comptime`
            -- read as the type under it.
            let [arg] := arguments | bad "Int.fromInteger expects one integer operand"
            unless (← context.nodeType callee) == .function .integer type do
              bad "Int.fromInteger must have type integer → the conversion's result type"
            unless (← context.nodeType arg) == .integer do
              bad "Int.fromInteger expects an integer operand"
            let predicate := ProgramSignatures.builtinIntPredicate type
            let (goal, evidence) ← readRowEvidence context.catalog context.variables
              context.assumptions context.fuel (← field callee "evidence")
            unless goal = predicate do
              bad "Int.fromInteger's evidence does not prove the builtin Int at its result type"
            let requirement ← addRow predicate evidence
            let argument ← readExpression context fuel arg
            return ← placeExpression context index type (.fromInteger argument type) [requirement]
          let some function := builtinFunction name
            | refuse s!"the builtin function {name}"
          let calleeId ← placeExpression context (← reserve context)
            (← context.nodeType callee) (.reference name (.builtinFunction function))
          let argumentIds ← arguments.mapM fun argument =>
            readExpression context fuel argument
          placeExpression context index type
            (.call calleeId argumentIds (.builtinFunction function))
      | _ =>
          let .function parameter _ ← context.nodeType callee
            | refuse "a call of a value whose type is no function type"
          let calleeId ← readExpression context fuel callee
          let argumentIds ← arguments.mapM fun argument =>
            readExpression context fuel argument
          placeExpression context index type
            (.call calleeId argumentIds (.indirect {
              argumentCount := arguments.length
              argumentTypeBeforeCoercion := parameter
              argumentTypeAfterCoercion := parameter }))

/-- A statement. A `sugar` is the statements it means, so the result is a list. -/
def readStatement (context : BodyContext) : Nat → Json → B (List StatementId)
  | 0, _ => bad "a body is nested too deep"
  | fuel + 1, json => do
      match ← kind json with
      | "sugar" => readStatements context fuel (← listField json "means")
      | "let" =>
          let index ← reserve context
          let comptimeLocal := field? json "comptime" == some (.bool true)
          let initializer ← match field? json "init" with
            | some initializer => do pure (some (← readExpression context fuel initializer))
            | none => onlyValue context (← field json "ty") (← context.nodeType json) comptimeLocal
          let binder ← declareLocal context (← natField json "local")
            (← stringField json "name") (← context.nodeType json) comptimeLocal
          placeStatement context index (.letDecl binder initializer)
      | "assign" =>
          let index ← reserve context
          let value ← readExpression context fuel (← field json "value")
          placeStatement context index (.assignValue (← readPlace context json) .equal value)
      | "return" =>
          let index ← reserve context
          let value ← match field? json "value" with
            | some value => do pure (some (← readExpression context fuel value))
            | none => pure none
          placeStatement context index (.returnStmt value)
      | "expr" =>
          let index ← reserve context
          let expression ← readExpression context fuel (← field json "e")
          placeStatement context index (.expression expression true)
      | "if" =>
          let index ← reserve context
          let condition ← readExpression context fuel (← field json "cond")
          let thenBody ← withLocalScope (readStatements context fuel (← listField json "then"))
          let elseBody ← match field? json "else" with
            | some body => do
                some <$> withLocalScope (readStatements context fuel (← ofJson body.getArr?).toList)
            | none => pure none
          placeStatement context index (.ifThen condition thenBody elseBody)
      | "block" =>
          let index ← reserve context
          let body ← withLocalScope (readStatements context fuel (← listField json "body"))
          placeStatement context index (.block body)
      | "match" =>
          let index ← reserve context
          let scrutinees ← listField json "scrutinees"
          let (scrutinee, parts) ← match scrutinees with
            | [] => bad "a match without a scrutinee"
            | [scrutinee] => do pure (← readExpression context fuel scrutinee, [])
            | scrutinees => do
                let tuple ← reserve context
                let types ← (scrutinees.mapM context.nodeType : D (List Ty))
                let parts ← scrutinees.mapM fun scrutinee =>
                  readExpression context fuel scrutinee
                pure (← placeExpression context tuple (Ty.productMany types) (.tuple parts), parts)
          let ordinal ← modifyGet fun state =>
            (state.matchCount, { state with matchCount := state.matchCount + 1 })
          let scrutineeType ← match scrutinees with
            | [scrutinee] => context.nodeType scrutinee
            | scrutinees => Ty.productMany <$> (scrutinees.mapM context.nodeType : D (List Ty))
          let cases ← (← listField json "arms").mapM fun arm => withLocalScope do
            let before := (← get).labels
            let patterns ← (← listField arm "pats").mapM fun pattern =>
              readPattern context context.fuel pattern
            let after := (← get).labels
            -- The arm has a label, and each of its labels has a value.
            let labelled : Bool × Bool :=
              (decide (after.uses.size > before.uses.size),
                decide (after.requests.size = before.requests.size))
            let pattern ← match patterns with
              | [pattern] => pure pattern
              | patterns =>
                  if patterns.length = scrutinees.length then
                    pure (tuplePattern patterns (Ty.productMany (patterns.map (·.type))))
                  else
                    bad "a match arm does not have one pattern for each scrutinee"
            let body ← readStatements context fuel (← listField arm "body")
            return ({ span := emptySpan, pattern := pattern.typed, body : TypedMatchCase }, labelled)
          let hasLabel := cases.any (·.2.1)
          let valued := cases.all (·.2.2)
          let cases := cases.map (·.1)
          -- A label match whose labels all have values: its arms, as evaluated, must cover the
          -- scrutinee's type. One with a label still waiting is left out by the first reading.
          if hasLabel && valued then
            unless labelMatchCovers context.catalog context.owner scrutineeType cases do
              refuse s!"match {ordinal + 1}: its arms, with their labels evaluated, do not cover \
                {matchTypeName scrutinees}"
          placeStatement context index (.matchWith {
            scrutinee
            hiddenScrutinee := ⟨context.owner, ordinal⟩
            cases
            defaultBody := none
            requirements := cases.flatMap (·.pattern.requirements)
            parts })
      | "for" => withLocalScope do
          let index ← reserve context
          let initializer ← readItems context fuel (← listField json "init")
          let condition ← readExpression context fuel (← field json "cond")
          let post ← withLocalScope (readItems context fuel (← listField json "post"))
          let body ← readStatements context fuel (← listField json "body")
          placeStatement context index (.forLoop initializer condition post body)
      | "break" => placeStatement context (← reserve context) .breakStmt
      | "continue" => placeStatement context (← reserve context) .continueStmt
      | "assembly" =>
          let form ← Assembly.statement context.owner (← get).types context.parameters
            (← field json "body") context.profile (← get).sourceNames
          placeStatement context (← reserve context) form
      | other => bad s!"no statement is of kind {other}"

def readStatements (context : BodyContext) (fuel : Nat) (jsons : List Json)
    (recordEnds : Bool := false) : B (List StatementId) :=
  match fuel with
  | 0 => bad "a body is nested too deep"
  | fuel + 1 => do
      let mut ids : List StatementId := []
      for json in jsons do
        ids := ids ++ (← readStatement context fuel json)
        if recordEnds then
          modify fun s => { s with statementEnds := s.statementEnds.push s.nodes.size }
      pure ids

/-- The clauses of a loop's initializer or post step: each a `let`, an expression or an
assignment, a block standing for its statements. -/
def readItems (context : BodyContext) : Nat → List Json → B (List ForItemForm)
  | 0, _ => bad "a body is nested too deep"
  | fuel + 1, jsons => do
      let mut items : List ForItemForm := []
      for json in jsons do
        match ← kind json with
        | "sugar" => items := items ++ (← readItems context fuel (← listField json "means"))
        | "block" => items := items ++ (← readItems context fuel (← listField json "body"))
        | "let" =>
            let comptimeLocal := field? json "comptime" == some (.bool true)
            let initializer ← match field? json "init" with
              | some initializer => do pure (some (← readExpression context fuel initializer))
              | none => onlyValue context (← field json "ty") (← context.nodeType json) comptimeLocal
            let binder ← declareLocal context (← natField json "local")
              (← stringField json "name") (← context.nodeType json) (context.profile == .fullSource && comptimeLocal)
            items := items ++ [.letDecl binder initializer]
        | "expr" =>
            items := items ++ [.expression (← readExpression context fuel (← field json "e"))]
        | "assign" =>
            let value ← readExpression context fuel (← field json "value")
            items := items ++ [.assignValue (← readPlace context json) .equal value]
        | other => refuse s!"a loop clause of kind {other}"
      pure items

end

/-! ## A body -/

/-- Give each `match` its hidden scrutinee: the binders after the parameters and the
locals, in the order the matches are met. -/
def numberHiddenScrutinees (first : Nat) : Node → Node
  | .statement node =>
      match node.form with
      | .matchWith resolution =>
          .statement { node with
            form := .matchWith { resolution with
              hiddenScrutinee := { resolution.hiddenScrutinee with
                binderIndex := first + resolution.hiddenScrutinee.binderIndex } } }
      | _ => .statement node
  | node => node

private def buildBody (catalog : Catalog) (owner : Resolved.DeclarationId) (head : FunctionHead)
    (fuel : Nat) (roots : BodyContext → B (List StatementId)) (profile : SourceProfile := .compiler)
    (labels : Std.HashMap String (Except String SourceSemantics.Dynamic.Value) := {}) :
    D (BodyDefinition × Array Nat × BodyLabels) := do
  let context : BodyContext := {
    catalog
    owner
    parameters := head.parameters.length
    returnType := head.returnType
    variables := variablesOf owner head.typeParameters
    assumptions := head.predicates.toArray
    fuel, profile, labels }
  let inputs : List TypedBinder :=
    (head.parameters.zip (List.range head.parameters.length)).map fun (parameter, index) => {
      id := ⟨owner, index⟩
      name := parameter.name
      scheme := .mono parameter.type
      comptime := parameter.comptime }
  let initial : BodyState := {
    sourceNames := inputs.map (·.name)
    types := inputs.foldl (fun types binder =>
      types.insert binder.id.binderIndex binder.scheme.body) {} }
  let (roots, state) ← (roots context).run initial
  let first := head.parameters.length + state.locals
  pure ({
    owner
    type := functionType head.parameters head.returnType
    resultType := head.returnType
    returnComptime := head.returnComptime
    solvedRequirements := state.ledger.toList
    source := {
      owner
      inputs
      roots := roots.map .statement
      nodes := state.nodes.toList.map (numberHiddenScrutinees first) } }, state.statementEnds,
    state.labels)

/-- The body of a function with the head `head`, owned by the function itself or its impl, with
its labels: `labels` holds the values known so far. -/
def readBodyWithLabels (catalog : Catalog) (owner : Resolved.DeclarationId) (head : FunctionHead)
    (fuel : Nat) (statements : List Json) (profile : SourceProfile := .compiler)
    (labels : Std.HashMap String (Except String SourceSemantics.Dynamic.Value) := {}) :
    D (BodyDefinition × Array Nat × BodyLabels) :=
  buildBody catalog owner head fuel (fun context => readStatements context fuel statements true)
    profile labels

/-- The body of a function with the head `head`, owned by the function itself or its impl. -/
def readBodyWithPositions (catalog : Catalog) (owner : Resolved.DeclarationId) (head : FunctionHead)
    (fuel : Nat) (statements : List Json) (profile : SourceProfile := .compiler) : D (BodyDefinition × Array Nat) :=
  (fun (body, ends, _) => (body, ends)) <$> readBodyWithLabels catalog owner head fuel statements profile

/-- An ordinary definition for a checked bodyless std marker, using its declared binders. -/
def stringIntrinsicBody (catalog : Catalog) (owner : Resolved.DeclarationId) (head : FunctionHead)
    (fuel : Nat) (op : StringPrim) : D (BodyDefinition × Array Nat) :=
  (fun (body, ends, _) => (body, ends)) <$> buildBody catalog owner head fuel fun context => do
    let root ← reserve context
    let prim ← reserve context
    let arguments ← head.parameters.zipIdx.mapM fun (parameter, index) => do
      placeExpression context (← reserve context) parameter.type
        (.reference parameter.name (.local ⟨owner, index⟩))
    let value ← placeExpression context prim op.result (.stringPrim op arguments)
    placeStatement context root (.returnStmt (some value))

def readBody (catalog : Catalog) (owner : Resolved.DeclarationId) (head : FunctionHead)
    (fuel : Nat) (statements : List Json) (profile : SourceProfile := .compiler) : D BodyDefinition :=
  Prod.fst <$> readBodyWithPositions catalog owner head fuel statements profile

/-- The structural checks the inference makes of a source it produced, on a loaded body:
the reason of the first that fails. -/
def validateBody (body : BodyDefinition) : Except String Unit := do
  let describe {α : Type} (name : String) (result : Except SourceInference.Error α) :
      Except String α :=
    result.mapError fun error => s!"{name} fails: {reprStr error}"
  describe "validateSourceGraph" (Detail.validateSourceGraph body.source)
  describe "validateSourceLocalIdentities" (Detail.validateSourceLocalIdentities body.source)
  describe "validateSourceRequirementOwnership"
    (Detail.validateSourceRequirementOwnership body.source
      (body.solvedRequirements.map fun row => { id := row.id, predicate := row.predicate }))

end Solcore.Prove.Load
