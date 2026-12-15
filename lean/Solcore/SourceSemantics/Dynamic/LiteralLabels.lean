import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Literal labels and literal constants at a program's type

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

An expression literal at a closed program type, such as `let a: uint256 = 1`, is a constant the
same way: its resolution holds the value (`IntegerLiteralResolution.constant`), and the value rule
`fromIntegerLiteralConstant` returns it with no call. `LiteralConstantsEvaluate` ties it to the
literal: the literal's `fromInteger`, run as a label's, returns that value. A literal at a type
parameter of its body has no constant and runs its `fromInteger` at run time, through the
caller's dictionary.

Both runs are compile-time runs, and run in `comptimeProgram`: the program with each statement the
compiler does not evaluate at compile time replaced by an assembly block that calls a function no
block defines, which the Yul evaluator refuses. The compiler evaluates an assembly block made of
single-name assignments over 21 arithmetic, comparison and bit opcodes (`comptimeBlock`), and no
loop or compound assignment; a run that reaches anything else (memory, storage, the environment,
calls, logs, a halt, Yul control flow, a loop) has no outcome, and the label or the literal has no
value. Mutual recursion, the compiler's fuel and its inlining depth are not limits here.
-/

namespace Solcore.SourceSemantics.Dynamic

open Frontend Frontend.SourceInference TypeSystem

/-! ## The compile-time program -/

/-- An opcode the compiler computes at compile time, at its arity: upstream's
`yul_op_is_interpretable`. -/
def comptimeOpcode : Solcore.Evm.Opcode → Nat → Bool
  | .add, 2 | .sub, 2 | .mul, 2 | .div, 2 | .mod, 2 | .sdiv, 2 | .smod, 2 | .gt, 2 | .lt, 2
  | .sgt, 2 | .slt, 2 | .signextend, 2 | .eq, 2 | .iszero, 1 | .and, 2 | .or, 2 | .xor, 2
  | .not, 1 | .shl, 2 | .shr, 2 | .sar, 2 => true
  | _, _ => false

/-- The number of arguments of an assembly call. -/
def argsLength : Solcore.Evm.Yul.Args → Nat
  | .nil => 0
  | .cons _ tail => argsLength tail + 1

/-- The last component of an opcode's name, for a refusal's text. -/
def opcodeSpelling (op : Solcore.Evm.Opcode) : String :=
  ((reprStr op).splitOn ".").getLast?.getD (reprStr op)

mutual
  /-- Why the compiler does not evaluate an assembly expression at compile time, if it does:
  only word literals, names and calls of `comptimeOpcode`s. -/
  def comptimeExprRefusal? : Solcore.Evm.Yul.Expr → Option String
    | .lit (.word _) | .var _ => none
    | .lit (.string _) => some "a string literal in assembly"
    | .call (.function name) _ => some s!"the assembly function {name}"
    | .call (.opcode op) arguments =>
        if comptimeOpcode op (argsLength arguments) then comptimeArgsRefusal? arguments
        else some (opcodeSpelling op)

  def comptimeArgsRefusal? : Solcore.Evm.Yul.Args → Option String
    | .nil => none
    | .cons head tail => (comptimeExprRefusal? head).orElse fun _ => comptimeArgsRefusal? tail
end

/-- Why the compiler does not evaluate an assembly block at compile time, if it does: each
statement assigns one name an expression of `comptimeExprRefusal?`'s. -/
def comptimeBlockRefusal? : Solcore.Evm.Yul.Block → Option String
  | .nil => none
  | .cons (.assign [_] value) rest =>
      (comptimeExprRefusal? value).orElse fun _ => comptimeBlockRefusal? rest
  | .cons (.assign _ _) _ => some "an assembly assignment to more than one name"
  | .cons (.let_ _ _) _ => some "assembly let"
  | .cons (.if_ _ _) _ => some "assembly if"
  | .cons (.switch _ _) _ => some "assembly switch"
  | .cons (.for_ _ _ _ _) _ => some "assembly for"
  | .cons (.function _ _ _ _) _ => some "an assembly function"
  | .cons (.block _) _ => some "an assembly block in a block"
  | .cons (.expr _) _ => some "an assembly expression statement"
  | .cons .leave _ | .cons .break_ _ | .cons .continue_ _ => some "assembly leave, break or continue"

/-- The prefix of the function a refused statement calls. -/
def comptimeRefusalPrefix : String := "comptime: "

/-- A statement the Yul evaluator refuses: an assembly block calling a function no block defines,
named for why the compiler does not evaluate the statement it replaces. -/
def comptimeRefused (reason : String) : StatementForm :=
  .assembly [] (.cons (.expr (.call (.function (comptimeRefusalPrefix ++ reason)) .nil)) .nil)

/-- A statement as a compile-time run executes it: an assembly block out of `comptimeBlock`'s form,
a loop and a compound assignment are refused. -/
def comptimeStatement (form : StatementForm) : StatementForm :=
  match form with
  | .assembly locals block =>
      match comptimeBlockRefusal? block with
      | none => .assembly locals block
      | some reason => comptimeRefused reason
  | .forLoop .. | .whileLoop .. => comptimeRefused "a loop"
  | .assignValue assignment operator value =>
      if operator = .equal then .assignValue assignment operator value
      else comptimeRefused "a compound assignment"
  | .assignBitNot _ => comptimeRefused "a compound assignment"
  | other => other

/-- A body as a compile-time run executes it. -/
def comptimeBody (body : BodyDefinition) : BodyDefinition :=
  { body with source := { body.source with nodes := body.source.nodes.map fun
      | .statement node => .statement { node with form := comptimeStatement node.form }
      | node => node } }

/-- The program a compile-time run executes: each body as `comptimeBody`. Its signatures are the
program's. -/
def comptimeProgram (program : Program) : Program :=
  { program with
    functions := program.functions.map fun definition => { definition with body := comptimeBody definition.body }
    methods := program.methods.map fun definition => { definition with body := comptimeBody definition.body } }

/-! ## Labels -/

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
`labelContext` and run in `comptimeProgram` from `labelHeap` on the integer the spelling denotes,
returns `value`, which `pattern` matches in `body`'s context with no binding. -/
def LiteralLabelEvaluates (program : Program) (body : BodyDefinition) (type : Ty)
    (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (pattern : List MatchPatternInstruction) : Prop :=
  ∃ (integer : Int) (evidence : PredicateEvidence) (bodyInstance : BodyInstance)
    (calleeEvidence : EvidenceEnvironment) (value : Value) (after : Heap),
    literal.targetType = type ∧
    SignedLiteralDenotes source literal.rawValue integer ∧
    ¬ literal.targetType.IntegerLiteralCarrier ∧
    FromIntegerMethodSelected (comptimeProgram program)
      (labelContext program body.owner literal evidence) []
      literal.requirement literal.targetType bodyInstance calleeEvidence ∧
    BodyInvokes (comptimeProgram program) bodyInstance calleeEvidence labelHeap [.integer integer]
      value after ∧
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

/-! ## Constants -/

/-- A literal of `body`, spelled `source`, has the constant `constant`: its type is closed and no
builtin integer type, and its `fromInteger`, selected in `labelContext` with `evidence` and run in
`comptimeProgram` from `labelHeap` on the integer the spelling denotes, returns the constant's
value. -/
def LiteralConstantEvaluates (program : Program) (body : BodyDefinition)
    (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (constant : ConstantValue) : Prop :=
  ∃ (integer : Int) (evidence : PredicateEvidence) (bodyInstance : BodyInstance)
    (calleeEvidence : EvidenceEnvironment) (after : Heap),
    literal.targetType.freeVariables = [] ∧
    SignedLiteralDenotes source literal.rawValue integer ∧
    ¬ literal.targetType.IntegerLiteralCarrier ∧
    FromIntegerMethodSelected (comptimeProgram program)
      (labelContext program body.owner literal evidence) []
      literal.requirement literal.targetType bodyInstance calleeEvidence ∧
    BodyInvokes (comptimeProgram program) bodyInstance calleeEvidence labelHeap [.integer integer]
      constant.toValue after

/-- Every literal of a body with a constant has that constant. -/
def BodyConstantsEvaluate (program : Program) (body : BodyDefinition) : Prop :=
  ∀ node ∈ body.source.nodes, ∀ (expression : ExpressionNode) source literal constant,
    node = .expression expression → expression.form = .fromIntegerLiteral source literal →
      literal.constant = some constant →
        LiteralConstantEvaluates program body source literal constant

/-- A program is admitted with its literals' constants when every constant of every body is its
literal's. -/
structure LiteralConstantsEvaluate (program : Program) : Prop where
  functions : ∀ definition ∈ program.functions, BodyConstantsEvaluate program definition.body
  methods : ∀ definition ∈ program.methods, BodyConstantsEvaluate program definition.body

end Solcore.SourceSemantics.Dynamic
