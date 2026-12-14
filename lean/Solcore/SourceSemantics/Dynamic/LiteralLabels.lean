import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Literal labels at a program's type

A numeric pattern at a type that is no builtin integer type but has an `Int` implementation,
such as std's `uint256`, is a *label*: the constant `fromInteger(literal)` of that type. Its typed
resolution `integerLiteralVia source literal pattern` holds the label's value as the structural
pattern `pattern`, and matching reads only `pattern` (`matchPatternResolutionInstructions`): the
dynamic rules have no case of their own for a label, matching stays pure, and an arm whose label
evaluates to an earlier arm's pattern is never selected (first match).

What ties `pattern` to the literal is a premise on the program's admission,
`LiteralLabelsEvaluate`: for each label of each body, the literal's `fromInteger`, selected as
`FromIntegerMethodSelected` and run from `labelHeap`, returns a value that `pattern` matches with no
binding, and `pattern` has no wildcard and no binder. A label whose `fromInteger` faults, or returns
a value that no such pattern matches (a closure, a heap array, a string), has no such pattern: the
body is ill-formed, and no run of it ever reaches the label.
-/

namespace Solcore.SourceSemantics.Dynamic

open Frontend Frontend.SourceInference TypeSystem

/-- The heap a label's `fromInteger` runs from: no cell, and the EVM state whose every field has
its default (`Evm.State`'s `{}`: zero storage and transient storage, empty memory, returndata and
logs, no account, the default call and block). A label is a compile-time constant: the compiler
evaluates it with no chain state, and the relation evaluates it from this one state. -/
def labelHeap : Heap := { cells := [], evm := {} }

/-- The context a body's own patterns are read in: its declaration's, before any instantiation. -/
def definitionContext (program : Program) (body : BodyDefinition) : Context :=
  declarationContext program.signatures body.owner [] [] body.solvedRequirements

/-- The context a label's `fromInteger` is selected in, in a body of `owner`: the program's
catalog, no assumption and one row, the label's `Int` requirement, solved by `evidence`. A label is
closed: it takes no evidence from its body, and its requirement names this row only. -/
def labelContext (program : Program) (owner : Resolved.DeclarationId)
    (literal : IntegerLiteralResolution) (evidence : PredicateEvidence) : Context :=
  declarationContext program.signatures owner [] []
    [{ id := literal.requirement, predicate := literal.predicate, evidence }]

/-- An instruction of a label's pattern: no wildcard and no binder, so the pattern matches only
the label's value. -/
def labelInstruction : MatchPatternInstruction → Bool
  | .wildcard | .binder _ => false
  | _ => true

/-- A label of `body`, at `type`, spelled `source`: its `fromInteger` at `type`, selected in
`labelContext` and run from `labelHeap` on the integer the spelling denotes, returns `value`, which
`pattern` matches in `body`'s context with no binding. -/
def LiteralLabelEvaluates (program : Program) (body : BodyDefinition) (type : Ty)
    (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (pattern : List MatchPatternInstruction) : Prop :=
  ∃ (integer : Int) (evidence : PredicateEvidence) (bodyInstance : BodyInstance)
    (calleeEvidence : EvidenceEnvironment) (value : Value) (after : Heap),
    literal.targetType = type ∧
    SignedLiteralDenotes source literal.rawValue integer ∧
    ¬ literal.targetType.IntegerLiteralCarrier ∧
    FromIntegerMethodSelected program (labelContext program body.owner literal evidence) []
      literal.requirement literal.targetType bodyInstance calleeEvidence ∧
    BodyInvokes program bodyInstance calleeEvidence labelHeap [.integer integer] value after ∧
    PatternInstructionMatches (definitionContext program body) value pattern [] [] ∧
    pattern.all labelInstruction = true

/-- Every label of a body evaluates. -/
def BodyLabelsEvaluate (program : Program) (body : BodyDefinition) : Prop :=
  ∀ node ∈ body.source.nodes, ∀ (statement : StatementNode) (resolution : MatchResolution),
    node = .statement statement → statement.form = .matchWith resolution →
      ∀ arm ∈ resolution.cases, ∀ source literal pattern,
        arm.pattern.resolution = .integerLiteralVia source literal pattern →
          LiteralLabelEvaluates program body arm.pattern.type source literal pattern

/-- A program is admitted with its labels when every label of every body evaluates. -/
structure LiteralLabelsEvaluate (program : Program) : Prop where
  functions : ∀ definition ∈ program.functions, BodyLabelsEvaluate program definition.body
  methods : ∀ definition ∈ program.methods, BodyLabelsEvaluate program definition.body

end Solcore.SourceSemantics.Dynamic
