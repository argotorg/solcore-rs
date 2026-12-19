import Solcore.Prove.Load.Body
import Solcore.Prove.Load.Library
import Solcore.Prove.Load.Canonical
import Solcore.Prove.Eval.Labels

/-!
# Labels and literal constants of a checked body

A checked body holds a literal pattern at a program's type as an integer literal pattern, and an
expression literal at a closed program type, such as `return 1` at std's `uint256`, as a literal
with no constant. (The frontend refuses a literal pattern at std's nominal `uint256` today.) The SAIL reader resolves both (`Load/Labels.lean`); `resolveBody` gives a
checked body the same resolutions, with the same evaluation and the same reasons:

- a label becomes `integerLiteralVia` with the structural pattern of its `fromInteger`'s value,
  run by `Eval.labelRun?` with the label's evidence and `labelRequirement`; its row leaves the
  ledger and the rows of its pattern's word and integer leaves join it (`valuePattern`);
- an expression literal gets the constant `Eval.labelRun?` gives (`Dynamic.valueConstant?`);
- a match with a label whose arms, labels evaluated, do not cover its scrutinee's type by the
  frontend's decision leaves its body out.

A body is left out with the reason the SAIL reader gives in the same case. Names in reasons are
the published names of the types.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load.SourcePrelude.Labels

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open TypeSystem (Ty)

/-- Why a body is not resolved: left out with a reason, or a defect of the producer. -/
inductive Failure where
  | leftOut (reason : String)
  | bad (message : String)

abbrev R := StateT Nat (Except Failure)

private def refuse {α : Type} (reason : String) : R α := throw (.leftOut reason)
private def bad {α : Type} (message : String) : R α := throw (.bad message)

/-- How a type is named in a reason: its data type's published name, as the document names its
`adt`; a type parameter; otherwise the type. -/
def typeName (dataName : Resolved.DeclarationId → Option String) : Ty → String
  | .application function _ => typeName dataName function
  | .constructor (.declaration id) => (dataName id).getD (reprStr id)
  | .parameter _ => "a type parameter"
  | type => reprStr type

/-- A literal's spelling in a reason: decimal, as the document writes it. -/
def spelling (source : Syntax.CoreLiteralValue) : String :=
  match numericLiteralValue? source with
  | some magnitude => toString magnitude
  | none => reprStr source

/-- A new ledger row of the builtin `Int` at a word or an integer leaf. -/
private def leafRow (type : Ty) : R SolvedRequirement := do
  let predicate := ProgramSignatures.builtinIntPredicate type
  let evidence : PredicateEvidence :=
    if type = Ty.word then .implementation (.byImpl predicate (.builtin .intWord) [])
    else .implementation (.byImpl predicate (.builtin .intInteger) [])
  let index ← modifyGet fun next => (next, next + 1)
  return { id := ⟨index⟩, predicate, evidence }

/-- The structural pattern of a label's value at `type`, as `Load.valuePattern` builds it: its
instructions and the rows of its word and integer leaves. -/
def valuePattern : Nat → Ty → Dynamic.Value → R (List MatchPatternInstruction × List SolvedRequirement)
  | 0, _, _ => refuse "its value is nested too deep"
  | fuel + 1, type, value => do
      let leaf (spelling : String) (rawValue : Nat) :
          R (List MatchPatternInstruction × List SolvedRequirement) := do
        let row ← leafRow type
        pure ([.integerLiteral (.decimal spelling) { rawValue, targetType := type, requirement := row.id }],
          [row])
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
              let (leftPattern, leftRows) ← valuePattern fuel leftType left
              let (rightPattern, rightRows) ← valuePattern fuel rightType right
              pure (.tuple 2 :: leftPattern ++ rightPattern, leftRows ++ rightRows)
          | _ => refuse "its value has a pair at a type that is not a pair"
      | .constructed instantiation arguments => do
          unless instantiation.resultType = type ∧
              arguments.length = instantiation.payloadTypes.length do
            refuse "its value is a constructor at another type"
          let children ← (instantiation.payloadTypes.zip arguments).mapM fun (field, argument) =>
            valuePattern fuel field argument
          pure (.constructor instantiation arguments.length :: children.flatMap (·.1),
            children.flatMap (·.2))
      | _ => refuse "its value is no pattern value: no constructor, pair, word, integer or bool"

/-- What a resolved body holds: each label with its pattern, each literal with its constant, for
the checks on the published program. -/
structure Uses where
  labels : Array (Ty × Syntax.CoreLiteralValue × IntegerLiteralResolution × PredicateEvidence ×
    List MatchPatternInstruction) := #[]
  constants : Array (Syntax.CoreLiteralValue × IntegerLiteralResolution × PredicateEvidence ×
    ConstantValue) := #[]

/-- What resolving one body reads. -/
structure Context where
  /-- The program a label's `fromInteger` runs in: `Dynamic.comptimeProgram` of the program. -/
  run : Program
  dataTypes : List ProgramDataSignature
  dataName : Resolved.DeclarationId → Option String
  /-- The nesting a label's value may have: the reader's (`defaultFuel`). -/
  fuel : Nat := defaultFuel

/-- Whether a literal at `type` is read through its `fromInteger`, as the writer writes it with
`via`: at a type that is no builtin integer type. -/
def throughFromInteger (type : Ty) : Bool := !Eval.integerLiteralCarrier type

/-- Evidence through one of the body's assumptions: the writer's `given`. -/
private def given : PredicateEvidence → Bool
  | .assumption _ | .implementation (.byAssumption _) => true
  | _ => false

/-- Whether a match's arms cover its scrutinee's type, by the frontend's decision, with the
program's data types (`Load.labelMatchCovers`). -/
def covers (dataTypes : List ProgramDataSignature) (owner : Resolved.DeclarationId)
    (scrutineeType : Ty) (cases : List TypedMatchCase) : Bool :=
  let inference : SourceInference.Context := {
    environment := { modules := [], declarations := [] }
    signatures := {
      functions := []
      implRules := []
      traits := []
      implementations := []
      dataTypes }
    scope := { currentModule := owner.moduleId, genericOwner := owner, genericParameters := [] } }
  let state : SourceInference.State := {
    owner := owner
    inference := .initial
    locals := []
    inputs := []
    localBinders := []
    nextLocal := 0 }
  SourceInference.Detail.coversMatchCases inference state scrutineeType cases

section
variable (context : Context) (owner : Resolved.DeclarationId) (ledger : List SolvedRequirement)

private def evidenceOf (id : RequirementId) : R PredicateEvidence := do
  let some row := ledger.find? (·.id == id) | bad s!"requirement {id.index} has no row"
  return row.evidence

/-- One label: its pattern and rows, as the reader's second reading builds them. -/
private def label (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution) :
    R (IntegerLiteralResolution × PredicateEvidence × List MatchPatternInstruction ×
      List SolvedRequirement) := do
  let type := literal.targetType
  let name := s!"the label {spelling source} at {typeName context.dataName type}"
  let evidence ← evidenceOf ledger literal.requirement
  if given evidence then
    refuse s!"{name}: its value depends on the type argument, so it is no compile-time constant"
  let literal := { literal with requirement := labelRequirement }
  match Eval.labelRun? context.run owner type source literal evidence with
  | .failed reason => refuse s!"{name}: {reason}"
  | .value value _ =>
      let (pattern, rows) ← tryCatch (valuePattern context.fuel type value) fun
        | .leftOut reason => refuse s!"{name}: {reason}"
        | failure => throw failure
      return (literal, evidence, pattern, rows)

/-- A label's row and the rows of its pattern's leaves, which stand where it stood. -/
abbrev Replaced := List (RequirementId × List SolvedRequirement)

/-- A pattern's instructions with each label replaced by its value's pattern, the rows replaced,
and the labels. -/
private def instructions : List MatchPatternInstruction →
    R (List MatchPatternInstruction × Replaced × Uses)
  | [] => pure ([], [], {})
  | .integerLiteral source literal :: rest => do
      if throughFromInteger literal.targetType then
        let (literal', evidence, pattern, rows) ← label context owner ledger source literal
        let (tail, replaced, uses) ← instructions rest
        pure (pattern ++ tail, (literal.requirement, rows) :: replaced,
          { uses with labels := #[(literal.targetType, source, literal', evidence, pattern)] ++
              uses.labels })
      else
        let (tail, replaced, uses) ← instructions rest
        pure (.integerLiteral source literal :: tail, replaced, uses)
  | instruction :: rest => do
      let (tail, replaced, uses) ← instructions rest
      pure (instruction :: tail, replaced, uses)

/-- A match pattern with its labels resolved, and the rows replaced. -/
private def pattern (p : TypedMatchPattern) : R (TypedMatchPattern × Replaced × Uses) := do
  let nested (rebuild : List MatchPatternInstruction → MatchPatternResolution)
      (args : List MatchPatternInstruction) : R (MatchPatternResolution × Replaced × Uses) := do
    let (args, replaced, uses) ← instructions context owner ledger args
    pure (rebuild args, replaced, uses)
  let (resolution, replaced, uses) ← match p.resolution with
    | .integerLiteral source literal =>
        if throughFromInteger literal.targetType then do
          let (literal', evidence, instrs, rows) ← label context owner ledger source literal
          pure (.integerLiteralVia source literal' instrs, [(literal.requirement, rows)],
            { labels := #[(literal.targetType, source, literal', evidence, instrs)] })
        else pure (p.resolution, [], {})
    | .constructor instantiation args => nested (.constructor instantiation) args
    | .tuple args => nested .tuple args
    | .uint256Word args => nested .uint256Word args
    | resolution => pure (resolution, [], {})
  for (id, _) in replaced do
    unless p.requirements.contains id do bad s!"a label's row {id.index} is not its pattern's"
  let requirements := p.requirements.flatMap fun id =>
    match replaced.find? (·.1 == id) with
    | some (_, rows) => rows.map (·.id)
    | none => [id]
  return ({ p with resolution, requirements }, replaced, uses)

end

private def nodeType (source : TypedSource) (id : ExpressionId) : Option Ty :=
  (source.lookupExpression? id).map (·.type)

/-- Resolve a body's labels and literal constants, or say why the body is left out. `ordinal`
gives a match statement's number among the body's matches in reading order. -/
def resolveBody (context : Context) (body : BodyDefinition) (ordinal : StatementId → Option Nat) :
    Except Failure (BodyDefinition × Uses) := do
  let owner := body.owner
  let ledger := body.solvedRequirements
  let next := ledger.foldl (fun n row => max n (row.id.index + 1)) 0
  let run : R (BodyDefinition × Uses) := do
    let mut nodes : Array Node := #[]
    let mut dropped : List RequirementId := []
    let mut added : List SolvedRequirement := []
    let mut uses : Uses := {}
    for node in body.source.nodes do
      match node with
      | .expression n =>
          let literal? := match n.form with
            | .fromIntegerLiteral source literal => some (source, literal, true)
            | .integerLiteral source literal => some (source, literal, false)
            | _ => none
          match literal? with
          | some (source, literal, via) =>
              if literal.madeByFromInteger && !mentionsParameter literal.targetType then
                let name := s!"the literal {spelling source} at \
                  {typeName context.dataName literal.targetType}"
                let evidence ← evidenceOf ledger literal.requirement
                let constant ← match Eval.labelRun? context.run owner literal.targetType source
                    literal evidence with
                  | .failed reason => refuse s!"{name}: {reason}"
                  | .value value _ =>
                      match Dynamic.valueConstant? value with
                      | none => refuse s!"{name}: its fromInteger's value is no constant (it holds \
                          a closure, a location, a string or a mapping)"
                      | some constant => pure constant
                let literal := { literal with constant := some constant }
                let use := (source, literal, evidence, constant)
                uses := { uses with constants := uses.constants.push use }
                let form := if via then .fromIntegerLiteral source literal
                  else .integerLiteral source literal
                nodes := nodes.push (.expression { n with form })
              else nodes := nodes.push node
          | none => nodes := nodes.push node
      | .statement s =>
          match s.form with
          | .matchWith m =>
              let mut resolvedCases : Array TypedMatchCase := #[]
              let mut hasLabel := false
              let mut replaced : Replaced := []
              for c in m.cases do
                let (p, r, u) ← pattern context owner ledger c.pattern
                resolvedCases := resolvedCases.push { c with pattern := p }
                hasLabel := hasLabel || !r.isEmpty
                replaced := replaced ++ r
                uses := { labels := uses.labels ++ u.labels, constants := uses.constants }
              dropped := dropped ++ replaced.map (·.1)
              added := added ++ replaced.flatMap (·.2)
              let cases := resolvedCases.toList
              if hasLabel then
                let some scrutineeType := nodeType body.source m.scrutinee
                  | bad "a match's scrutinee has no node"
                unless covers context.dataTypes owner scrutineeType cases do
                  let names := m.parts.map fun part =>
                    ((nodeType body.source part).map (typeName context.dataName)).getD "?"
                  let typeText := match names with
                    | [] => typeName context.dataName scrutineeType
                    | names => "(" ++ ", ".intercalate names ++ ")"
                  let number := ((ordinal s.id).getD 0) + 1
                  refuse s!"match {number}: its arms, with their labels evaluated, do not cover \
                    {typeText}"
              -- The match owns its patterns' rows: a label's leaves stand where its row stood.
              let requirements := m.requirements.flatMap fun id =>
                match replaced.find? (·.1 == id) with
                | some (_, rows) => rows.map (·.id)
                | none => [id]
              nodes := nodes.push (.statement { s with form := .matchWith { m with cases, requirements } })
          | _ => nodes := nodes.push node
    let solvedRequirements := ledger.filter (fun row => !dropped.contains row.id) ++ added
    return ({ body with solvedRequirements, source := { body.source with nodes := nodes.toList } },
      uses)
  (run.run' next)

/-- Whether a body has a label or a literal at a closed program type: one the reader's first
reading leaves out, asking for its value. -/
def asks (body : BodyDefinition) : Bool :=
  let instructionAsks : MatchPatternInstruction → Bool
    | .integerLiteral _ literal => throughFromInteger literal.targetType
    | _ => false
  body.source.nodes.any fun
    | .expression n => match n.form with
      | .fromIntegerLiteral _ literal | .integerLiteral _ literal =>
          literal.madeByFromInteger && !mentionsParameter literal.targetType
      | _ => false
    | .statement s => match s.form with
      | .matchWith m => m.cases.any fun c => match c.pattern.resolution with
        | .integerLiteral _ literal => throughFromInteger literal.targetType
        | .constructor _ args | .tuple args | .uint256Word args => args.any instructionAsks
        | _ => false
      | _ => false

/-- The checks the reader runs on the loaded program (`resolveLabels`): each label and each
constant of a published body, on `loaded` and its compile-time run. -/
def check (loaded run : Program) (body : BodyDefinition) (uses : Uses) : Option String := Id.run do
  for (type, source, literal, evidence, pattern) in uses.labels do
    if let some reason := Eval.labelChecks? loaded run body type source literal evidence pattern then
      return some s!"the label {spelling source} does not check on the loaded program: {reason}"
  for (source, literal, evidence, constant) in uses.constants do
    if let some reason := Eval.constantChecks? run body source literal evidence constant then
      return some s!"the literal {spelling source} does not check on the loaded program: {reason}"
  return none

end Solcore.Prove.Load.SourcePrelude.Labels
