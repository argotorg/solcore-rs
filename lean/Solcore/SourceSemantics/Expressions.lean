import Solcore.SourceSemantics.Requirements
import Solcore.Frontend.WordLiteral
import Solcore.SourceSemantics.Binders
import Solcore.SourceSemantics.Instantiation
import Solcore.SourceSemantics.Types

/-!
# Literals, operators, calls, patterns and places

The construct-level rules that `Static` assembles. Main declarations: `IntegerLiteralValid`,
`WordLiteralValid`, `UnaryOperatorHasType`, `BinaryOperatorHasType`, `DeclarationApplicationValid`,
`IndirectApplicationValid`, `TypedMatchPatternHasType`, `PlaceHasType`, `AssignmentHasType`.
-/

section
-- leanmerge: from Solcore.SourceSemantics.Calls
/-!
Declarative profiles for resolved source calls.

These relations validate the call metadata retained by the occurrence graph.
They do not enumerate overload candidates, rank conversions, or run the source
checker.  Argument-expression typing is supplied by the main static-semantics
judgment.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- A direct call instantiation exposes the exact catalog parameter list,
bundled result type, and instantiated declaration predicates. -/
inductive DeclarationApplicationValid (context : Context)
    (instantiation : DeclarationInstantiation) :
    List TypeSystem.Ty → TypeSystem.Ty → List ProgramPredicate → Prop where
  | intro
      {signature : ProgramFunctionSignature}
      {parameterTypes : List TypeSystem.Ty}
      {resultType : TypeSystem.Ty}
      {predicates : List ProgramPredicate}
      (signature_mem : signature ∈ context.signatures.functions)
      (valid : SourceSemantics.DeclarationInstantiation.Admissible
        context instantiation)
      (declaration_eq : instantiation.declaration = signature.id)
      (parameter_types_eq :
        signature.parameterTypes.map
          (TypeSystem.ParameterSubstitution.apply
            instantiation.parameterSubstitution) = parameterTypes)
      (result_type_eq :
        TypeSystem.ParameterSubstitution.apply
          instantiation.parameterSubstitution
          (TypeSystem.Ty.productMany signature.returnTypes) = resultType)
      (function_type_eq : instantiation.type =
        .function (TypeSystem.Ty.productMany parameterTypes) resultType)
      (predicates_eq : instantiation.predicates = predicates) :
      DeclarationApplicationValid context instantiation parameterTypes
        resultType predicates

/-- The synthetic callee inserted for a selected direct declaration call.
Its declaration predicates are owned by the call occurrence, so this reference
has neither requirements nor output coercions. -/
inductive DirectDeclarationCalleeValid
    (context : Context) (source : TypedSource) :
    ExpressionId → DeclarationInstantiation → Prop where
  | intro
      {id : ExpressionId}
      {node : ExpressionNode}
      {name : String}
      {instantiation : DeclarationInstantiation}
      (contains : ContainsExpression source id node)
      (form_eq : node.form = .reference name (.declaration instantiation))
      (instantiation_valid :
        SourceSemantics.DeclarationInstantiation.Admissible context instantiation)
      (type_eq : node.type = instantiation.type)
      (requirements_eq : node.requirements = [])
      (coercions_eq : node.coercions = []) :
      DirectDeclarationCalleeValid context source id instantiation

/-- The synthetic callee inserted for a compiler-provided builtin call. -/
inductive DirectBuiltinCalleeValid (source : TypedSource) :
    ExpressionId → BuiltinFunctionId → Prop where
  | intro
      {id : ExpressionId}
      {node : ExpressionNode}
      {name : String}
      {function : BuiltinFunctionId}
      (contains : ContainsExpression source id node)
      (form_eq : node.form = .reference name (.builtinFunction function))
      (type_eq : node.type = function.type)
      (requirements_eq : node.requirements = [])
      (coercions_eq : node.coercions = []) :
      DirectBuiltinCalleeValid source id function

/-- Current direct-call metadata stores the selected-result coercions and any
later contextual coercions as one path.  This relation records the semantic
split and the exact interleaving of their evidence with signature evidence. -/
inductive DirectCallRequirementsValid (context : Context)
    (rawResult finalResult : TypeSystem.Ty)
    (predicates : List ProgramPredicate) :
    List RequirementId → List CoercionStep → Prop where
  | intro
      {selectedResult : TypeSystem.Ty}
      {selectedPath contextualPath : List CoercionStep}
      {signatureRequirements : List RequirementId}
      {requirements : List RequirementId}
      {coercions : List CoercionStep}
      (selected_valid : CoercionPathValid context rawResult selectedResult
        selectedPath)
      (contextual_valid : CoercionPathValid context selectedResult finalResult
        contextualPath)
      (signature_valid : RequirementSequenceProves context
        signatureRequirements predicates)
      (coercions_eq : coercions = selectedPath ++ contextualPath)
      (requirements_eq : requirements =
        coercionRequirementIds selectedPath ++
          (signatureRequirements ++ coercionRequirementIds contextualPath)) :
      DirectCallRequirementsValid context rawResult finalResult predicates
        requirements coercions

/-- Exact indirect-call metadata before the ordinary output coercion path. -/
inductive IndirectApplicationValid (context : Context)
    (metadata : IndirectCallResolution) (argumentTypes : List TypeSystem.Ty)
    (parameterType : TypeSystem.Ty) : Prop where
  | intro
      (count_eq : metadata.argumentCount = argumentTypes.length)
      (before_eq : metadata.argumentTypeBeforeCoercion =
        TypeSystem.Ty.productMany argumentTypes)
      (after_eq : metadata.argumentTypeAfterCoercion = parameterType)
      (path_valid : CoercionPathValid context
        metadata.argumentTypeBeforeCoercion parameterType
        metadata.argumentCoercions) :
      IndirectApplicationValid context metadata argumentTypes parameterType

namespace DirectCallRequirementsValid

theorem requirements_valid
    {context : Context} {rawResult finalResult : TypeSystem.Ty}
    {predicates : List ProgramPredicate}
    {requirements : List RequirementId} {coercions : List CoercionStep}
    (valid : DirectCallRequirementsValid context rawResult finalResult
      predicates requirements coercions) :
    RequirementIdsValid context requirements := by
  cases valid with
  | @intro selectedResult selectedPath contextualPath
      signatureRequirements requirements coercions selectedValid contextualValid
      signatureValid coercionsEq requirementsEq =>
      subst requirements
      intro id member
      change id ∈ coercionRequirementIds selectedPath ++
        (signatureRequirements ++ coercionRequirementIds contextualPath) at member
      rw [List.mem_append] at member
      rcases member with selectedMember | signatureOrContext
      · exact selectedValid.requirements_valid id selectedMember
      · rw [List.mem_append] at signatureOrContext
        rcases signatureOrContext with signatureMember | contextMember
        · exact signatureValid.ids_valid id signatureMember
        · exact contextualValid.requirements_valid id contextMember

end DirectCallRequirementsValid

end Solcore.SourceSemantics
end

section
-- leanmerge: from Solcore.SourceSemantics.Literals
/-!
Declarative numeric-literal meaning for resolved source occurrences.

Literal spelling is related to its mathematical natural-number value by the
existing proof-facing digit relation.  Selected integer targets are restricted
to the source domains implemented by the language semantics, `word`, `integer`
and the twelve fixed-width integer types. Their stable evidence identity must
prove the exact builtin `Int` predicate. The range of a fixed-width type is not
part of this static judgment: inference and the compiler reject a literal above
the type's greatest value, and the dynamic construction requires the range.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- A retained integer-literal resolution denotes its stored mathematical
value and owns exact evidence for a supported target type. -/
inductive IntegerLiteralValid (context : Context) :
    Syntax.CoreLiteralValue → IntegerLiteralResolution → Prop where
  | word
      {source : Syntax.CoreLiteralValue}
      {resolution : IntegerLiteralResolution}
      (meaning : NumericLiteralDenotes source resolution.rawValue)
      (target_eq : resolution.targetType = .word)
      (evidence : RequirementProves context resolution.requirement
        (ProgramSignatures.builtinIntPredicate resolution.targetType)) :
      IntegerLiteralValid context source resolution
  | integer
      {source : Syntax.CoreLiteralValue}
      {resolution : IntegerLiteralResolution}
      (meaning : NumericLiteralDenotes source resolution.rawValue)
      (target_eq : resolution.targetType = .integer)
      (evidence : RequirementProves context resolution.requirement
        (ProgramSignatures.builtinIntPredicate resolution.targetType)) :
      IntegerLiteralValid context source resolution
  /-- A literal at a fixed-width integer type. -/
  | fixed
      {source : Syntax.CoreLiteralValue}
      {resolution : IntegerLiteralResolution} {type : TypeSystem.FixedInteger}
      (meaning : NumericLiteralDenotes source resolution.rawValue)
      (target_eq : resolution.targetType = .fixed type)
      (evidence : RequirementProves context resolution.requirement
        (ProgramSignatures.builtinIntPredicate resolution.targetType)) :
      IntegerLiteralValid context source resolution
  /-- A negative literal (`-128`, folded by `Syntax.Unchecked.mark`): its
  spelling is `-` and a numeric spelling that denotes its magnitude, the
  resolution's raw value, at any literal carrier. -/
  | negative
      {source : Syntax.CoreLiteralValue}
      {resolution : IntegerLiteralResolution}
      (meaning : NegativeLiteralDenotes source resolution.rawValue)
      (carrier : resolution.targetType.IntegerLiteralCarrier)
      (evidence : RequirementProves context resolution.requirement
        (ProgramSignatures.builtinIntPredicate resolution.targetType)) :
      IntegerLiteralValid context source resolution

namespace IntegerLiteralValid

theorem requirement_valid
    {context : Context} {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (valid : IntegerLiteralValid context source resolution) :
    RequirementValid context resolution.requirement := by
  cases valid with
  | word _ _ evidence | integer _ _ evidence | fixed _ _ evidence | negative _ _ evidence =>
      exact ⟨_, evidence⟩

theorem target_supported
    {context : Context} {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (valid : IntegerLiteralValid context source resolution) :
    resolution.targetType.IntegerLiteralCarrier := by
  cases valid with
  | word _ target_eq _ => exact .inl target_eq
  | integer _ target_eq _ => exact .inr (.inl target_eq)
  | fixed _ target_eq _ => exact .inr (.inr ⟨_, target_eq⟩)
  | negative _ carrier _ => exact carrier

/-- A valid builtin literal's target is a carrier, which is closed, so no
substitution makes it the literal its type's `fromInteger` makes. -/
theorem closesAtFromInteger_eq_false
    {context : Context} {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (valid : IntegerLiteralValid context source resolution)
    (substitution : TypeSystem.Substitution) :
    resolution.closesAtFromInteger substitution = false := by
  have closed : resolution.targetType.freeVariables = [] := by
    rcases valid.target_supported with target | target | ⟨_, target⟩ <;> rw [target] <;> rfl
  simp [IntegerLiteralResolution.closesAtFromInteger, closed]

/-- Every declaratively valid integer-literal resolution selects an
admissible primitive target type. -/
theorem target_type_admissible
    {context : Context} {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (binders : TypeParameterBindersWellFormed context)
    (valid : IntegerLiteralValid context source resolution) :
    TypeAdmissible context resolution.targetType := by
  cases valid with
  | word _ targetEq _ =>
      rw [targetEq]
      exact TypeAdmissible.word binders
  | integer _ targetEq _ =>
      rw [targetEq]
      exact TypeAdmissible.integer binders
  | fixed _ targetEq _ =>
      rw [targetEq]
      exact TypeAdmissible.fixed binders _
  | negative _ carrier _ =>
      rcases carrier with targetEq | targetEq | ⟨_, targetEq⟩ <;> rw [targetEq]
      · exact TypeAdmissible.word binders
      · exact TypeAdmissible.integer binders
      · exact TypeAdmissible.fixed binders _

/-- Literal validity is stable under lexical-context growth when the target
retains the same signature catalog and solved requirement ledger. -/
theorem transportContext
    {sourceContext targetContext : Context}
    {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (signatures_eq : targetContext.signatures = sourceContext.signatures)
    (solved_eq : targetContext.solvedRequirements =
      sourceContext.solvedRequirements)
    (assumptions_mono : sourceContext.assumptions ⊆
      targetContext.assumptions)
    (valid : IntegerLiteralValid sourceContext source resolution) :
    IntegerLiteralValid targetContext source resolution := by
  cases valid with
  | word meaning target_eq evidence =>
      exact .word meaning target_eq
        (evidence.transportContext signatures_eq solved_eq assumptions_mono)
  | integer meaning target_eq evidence =>
      exact .integer meaning target_eq
        (evidence.transportContext signatures_eq solved_eq assumptions_mono)
  | fixed meaning target_eq evidence =>
      exact .fixed meaning target_eq
        (evidence.transportContext signatures_eq solved_eq assumptions_mono)
  | negative meaning carrier evidence =>
      exact .negative meaning carrier
        (evidence.transportContext signatures_eq solved_eq assumptions_mono)

end IntegerLiteralValid

/-- The integer a numeric literal of either sign denotes: its magnitude for a numeric spelling,
and its magnitude negated for a negative one (`NegativeLiteralDenotes`), as upstream passes a
negative literal to its type's `fromInteger`. -/
inductive SignedLiteralDenotes : Syntax.CoreLiteralValue → Nat → Int → Prop where
  | nonnegative {source : Syntax.CoreLiteralValue} {raw : Nat}
      (meaning : NumericLiteralDenotes source raw) :
      SignedLiteralDenotes source raw (Int.ofNat raw)
  | negative {source : Syntax.CoreLiteralValue} {raw : Nat}
      (meaning : NegativeLiteralDenotes source raw) :
      SignedLiteralDenotes source raw (-(Int.ofNat raw))

/-- A literal that its type's `fromInteger` makes: a numeric spelling of either
sign whose magnitude is the resolution's raw value (`SignedLiteralDenotes`), at
a target type whose builtin `Int` the literal's requirement proves, a builtin
integer type or a program's type with an implementation of `Int`. -/
structure FromIntegerLiteralValid (context : Context)
    (source : Syntax.CoreLiteralValue) (resolution : IntegerLiteralResolution) :
    Prop where
  meaning : ∃ value, SignedLiteralDenotes source resolution.rawValue value
  evidence : RequirementProves context resolution.requirement
    (ProgramSignatures.builtinIntPredicate resolution.targetType)

namespace FromIntegerLiteralValid

theorem requirement_valid
    {context : Context} {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (valid : FromIntegerLiteralValid context source resolution) :
    RequirementValid context resolution.requirement :=
  ⟨_, valid.evidence⟩

/-- Validity is stable under lexical-context growth that keeps the signature
catalog and the solved requirement ledger. -/
theorem transportContext
    {sourceContext targetContext : Context}
    {source : Syntax.CoreLiteralValue}
    {resolution : IntegerLiteralResolution}
    (signatures_eq : targetContext.signatures = sourceContext.signatures)
    (solved_eq : targetContext.solvedRequirements =
      sourceContext.solvedRequirements)
    (assumptions_mono : sourceContext.assumptions ⊆
      targetContext.assumptions)
    (valid : FromIntegerLiteralValid sourceContext source resolution) :
    FromIntegerLiteralValid targetContext source resolution :=
  ⟨valid.meaning,
    valid.evidence.transportContext signatures_eq solved_eq assumptions_mono⟩

end FromIntegerLiteralValid

/-- Compatibility literal nodes are the strict primitive-Word form. -/
inductive WordLiteralValid : Syntax.CoreLiteralValue → Prop where
  | intro {source : Syntax.CoreLiteralValue} {value : Nat}
      (meaning : NumericLiteralDenotes source value) :
      WordLiteralValid source

end Solcore.SourceSemantics
end

section
-- leanmerge: from Solcore.SourceSemantics.Operators
/-!
Declarative source-operator typing.

Primitive operators are listed directly.  User-defined operator behavior is
validated against the resolved trait catalog and the exact retained evidence;
no overload selector or trait-search procedure is invoked here.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- Arithmetic and bitwise binary spellings whose primitive result has the
same type as both operands. -/
inductive ArithmeticBinaryOperator : Syntax.BinaryOp → Prop where
  | multiply : ArithmeticBinaryOperator .multiply
  | divide : ArithmeticBinaryOperator .divide
  | modulo : ArithmeticBinaryOperator .modulo
  | add : ArithmeticBinaryOperator .add
  | subtract : ArithmeticBinaryOperator .subtract
  | bitAnd : ArithmeticBinaryOperator .bitAnd
  | bitXor : ArithmeticBinaryOperator .bitXor
  | bitOr : ArithmeticBinaryOperator .bitOr

/-- Shift spellings: the result has the value's type, and the amount is typed
independently of the value. -/
inductive ShiftBinaryOperator : Syntax.BinaryOp → Prop where
  | shiftLeft : ShiftBinaryOperator .shiftLeft
  | shiftRight : ShiftBinaryOperator .shiftRight

/-- The types of a shift amount: `word` and the unsigned fixed-width integer
types, as upstream's `ShiftAmount` instances have it. A signed amount is not one. -/
inductive ShiftAmountType : TypeSystem.Ty → Prop where
  | word : ShiftAmountType .word
  | unsigned {type : TypeSystem.FixedInteger} (unsigned : type.signed = false) :
      ShiftAmountType (.fixed type)

/-- The arithmetic of an `unchecked` block. On `word`, `+`, `-` and `*` wrap
like the checked operators, and `/` and `%` panic with `0x12` on a zero
divisor. -/
inductive UncheckedBinaryOperator : Syntax.BinaryOp → Prop where
  | uncheckedAdd : UncheckedBinaryOperator .uncheckedAdd
  | uncheckedSubtract : UncheckedBinaryOperator .uncheckedSubtract
  | uncheckedMultiply : UncheckedBinaryOperator .uncheckedMultiply
  | uncheckedDivide : UncheckedBinaryOperator .uncheckedDivide
  | uncheckedModulo : UncheckedBinaryOperator .uncheckedModulo

/-- Comparison spellings whose primitive result is Boolean. -/
inductive ComparisonBinaryOperator : Syntax.BinaryOp → Prop where
  | less : ComparisonBinaryOperator .less
  | greater : ComparisonBinaryOperator .greater
  | lessEqual : ComparisonBinaryOperator .lessEqual
  | greaterEqual : ComparisonBinaryOperator .greaterEqual
  | equal : ComparisonBinaryOperator .equal
  | notEqual : ComparisonBinaryOperator .notEqual

/-- The comparisons whose meaning on a fixed-width integer type is Word's on its
canonical words: `==` and `!=` on every type, and the orderings on the unsigned
types. -/
inductive FixedWordComparison (type : TypeSystem.FixedInteger) : Syntax.BinaryOp → Prop where
  | equal : FixedWordComparison type .equal
  | notEqual : FixedWordComparison type .notEqual
  | less (unsigned : type.signed = false) : FixedWordComparison type .less
  | greater (unsigned : type.signed = false) : FixedWordComparison type .greater
  | lessEqual (unsigned : type.signed = false) : FixedWordComparison type .lessEqual
  | greaterEqual (unsigned : type.signed = false) : FixedWordComparison type .greaterEqual

/-- The bitwise operators, whose meaning on every fixed-width integer type is
Word's: `& | ^` keep canonical words canonical, below `2^N` for `uintN` and
sign-extended from bit `N - 1` for `intN`. -/
inductive FixedWordBitwise (type : TypeSystem.FixedInteger) : Syntax.BinaryOp → Prop where
  | bitAnd : FixedWordBitwise type .bitAnd
  | bitXor : FixedWordBitwise type .bitXor
  | bitOr : FixedWordBitwise type .bitOr

/-- The orderings on a signed fixed-width integer type. They compare the
integers the canonical words stand for, so their meaning differs from Word's
unsigned orderings, and the evaluation rules choose it from the left operand's
static type. -/
inductive FixedSignedComparison (type : TypeSystem.FixedInteger) : Syntax.BinaryOp → Prop where
  | less (signed : type.signed = true) : FixedSignedComparison type .less
  | greater (signed : type.signed = true) : FixedSignedComparison type .greater
  | lessEqual (signed : type.signed = true) : FixedSignedComparison type .lessEqual
  | greaterEqual (signed : type.signed = true) : FixedSignedComparison type .greaterEqual

/-- Checked `+`, `-` and `*` on the fixed-width integer types: the exact result,
or `Panic(0x11)` when it lies outside the type's range. Their meaning differs
from Word's wrapping operations, and the evaluation rules choose it from the
left operand's static type. -/
inductive FixedCheckedArithmetic : Syntax.BinaryOp → Prop where
  | add : FixedCheckedArithmetic .add
  | subtract : FixedCheckedArithmetic .subtract
  | multiply : FixedCheckedArithmetic .multiply

/-- Checked `/` and `%` on the fixed-width integer types: the quotient rounded
toward zero and the remainder with the dividend's sign, `Panic(0x12)` on a zero
divisor, and `Panic(0x11)` when the quotient lies outside the type's range
(`MIN / -1`). Their meaning differs from Word's, and the evaluation rules
choose it from the left operand's static type. -/
inductive FixedCheckedDivision : Syntax.BinaryOp → Prop where
  | divide : FixedCheckedDivision .divide
  | modulo : FixedCheckedDivision .modulo

/-- Checked arithmetic and checked division are different operators. -/
theorem FixedCheckedArithmetic.not_division {operator : Syntax.BinaryOp}
    (arithmetic : FixedCheckedArithmetic operator) (division : FixedCheckedDivision operator) : False := by
  cases arithmetic <;> cases division

/-- Unchecked `+`, `-` and `*` on the fixed-width integer types: the exact
result wrapped to the type's width. On the types below 256 bits their meaning
differs from Word's wrapping, and the evaluation rules choose it from the left
operand's static type, as for the checked operators. -/
inductive FixedUncheckedArithmetic : Syntax.BinaryOp → Prop where
  | uncheckedAdd : FixedUncheckedArithmetic .uncheckedAdd
  | uncheckedSubtract : FixedUncheckedArithmetic .uncheckedSubtract
  | uncheckedMultiply : FixedUncheckedArithmetic .uncheckedMultiply

/-- Unchecked `/` and `%` on the fixed-width integer types: the quotient rounded
toward zero and the remainder with the dividend's sign, wrapped to the type's
width, so `MIN / -1` gives `MIN`, and `Panic(0x12)` on a zero divisor. -/
inductive FixedUncheckedDivision : Syntax.BinaryOp → Prop where
  | uncheckedDivide : FixedUncheckedDivision .uncheckedDivide
  | uncheckedModulo : FixedUncheckedDivision .uncheckedModulo

/-- Unchecked arithmetic and unchecked division are different operators. -/
theorem FixedUncheckedArithmetic.not_division {operator : Syntax.BinaryOp}
    (arithmetic : FixedUncheckedArithmetic operator) (division : FixedUncheckedDivision operator) : False := by
  cases arithmetic <;> cases division

/-- Unchecked arithmetic is unchecked. -/
theorem FixedUncheckedArithmetic.unchecked {operator : Syntax.BinaryOp}
    (kind : FixedUncheckedArithmetic operator) : UncheckedBinaryOperator operator := by
  cases kind <;> constructor

/-- Unchecked division is unchecked. -/
theorem FixedUncheckedDivision.unchecked {operator : Syntax.BinaryOp}
    (kind : FixedUncheckedDivision operator) : UncheckedBinaryOperator operator := by
  cases kind <;> constructor

/-- No checked arithmetic operator is unchecked. -/
theorem FixedCheckedArithmetic.not_unchecked {operator : Syntax.BinaryOp}
    (kind : FixedCheckedArithmetic operator) (unchecked : UncheckedBinaryOperator operator) : False := by
  cases kind <;> cases unchecked

/-- No checked division operator is unchecked. -/
theorem FixedCheckedDivision.not_unchecked {operator : Syntax.BinaryOp}
    (kind : FixedCheckedDivision operator) (unchecked : UncheckedBinaryOperator operator) : False := by
  cases kind <;> cases unchecked

/-- Every unchecked operator is unchecked arithmetic or unchecked division. -/
theorem UncheckedBinaryOperator.cases_fixed {operator : Syntax.BinaryOp}
    (kind : UncheckedBinaryOperator operator) :
    FixedUncheckedArithmetic operator ∨ FixedUncheckedDivision operator := by
  cases kind
  · exact .inl .uncheckedAdd
  · exact .inl .uncheckedSubtract
  · exact .inl .uncheckedMultiply
  · exact .inr .uncheckedDivide
  · exact .inr .uncheckedModulo

/-- The fixed-width integer types on which `~` is Word's: the signed ones, whose
canonical words stay sign-extended, and `uint256`. On the other unsigned types
`~` keeps only the low `N` bits. -/
inductive FixedWordBitNot (type : TypeSystem.FixedInteger) : Prop where
  | signed (signed : type.signed = true) : FixedWordBitNot type
  | full (full : type.width = .w256) : FixedWordBitNot type

/-- `~` on the unsigned fixed-width integer types below 256 bits. It keeps the
low `N` bits of Word's `~`, so its meaning differs from Word's, and the
evaluation rules choose it from the operand's static type. -/
inductive FixedNarrowBitNot (type : TypeSystem.FixedInteger) : Syntax.UnaryOp → Prop where
  | bitNot (unsigned : type.signed = false) (narrow : type.width ≠ .w256) :
      FixedNarrowBitNot type .bitNot

/-- The source spelling-to-trait-method assignment for operator forms which
remain operator nodes after resolution. -/
inductive BinaryTraitDispatch : Syntax.BinaryOp → String → String → Prop where
  | multiply : BinaryTraitDispatch .multiply "Mul" "mul"
  | divide : BinaryTraitDispatch .divide "Div" "div"
  | modulo : BinaryTraitDispatch .modulo "Mod" "mod"
  | add : BinaryTraitDispatch .add "Add" "add"
  | subtract : BinaryTraitDispatch .subtract "Sub" "sub"
  | bitAnd : BinaryTraitDispatch .bitAnd "BitAnd" "band"
  | bitXor : BinaryTraitDispatch .bitXor "BitXor" "bxor"
  | bitOr : BinaryTraitDispatch .bitOr "BitOr" "bor"
  | greater : BinaryTraitDispatch .greater "Ord" "gt"
  | equal : BinaryTraitDispatch .equal "Eq" "eq"
  | uncheckedAdd : BinaryTraitDispatch .uncheckedAdd "UncheckedAdd" "add"
  | uncheckedSubtract : BinaryTraitDispatch .uncheckedSubtract "UncheckedSub" "sub"
  | uncheckedMultiply : BinaryTraitDispatch .uncheckedMultiply "UncheckedMul" "mul"
  | uncheckedDivide : BinaryTraitDispatch .uncheckedDivide "UncheckedDiv" "div"
  | uncheckedModulo : BinaryTraitDispatch .uncheckedModulo "UncheckedMod" "mod"

/-- Unary operator forms with trait dispatch. -/
inductive UnaryTraitDispatch : Syntax.UnaryOp → String → String → Prop where
  | bitNot : UnaryTraitDispatch .bitNot "BitNot" "bnot"

/-- A uniquely named operator method has the required instantiated signature
and produces the declaration-ordered primary and method predicates. It has no
type parameters of its own, as an operator records no type arguments to
instantiate them. -/
inductive OperatorProfileInstantiates
    (context : Context) (traitName methodName : String)
    (operand : TypeSystem.Ty) (parameterTypes returnTypes : List TypeSystem.Ty) :
    List ProgramPredicate → Prop where
  | intro
      {signature : ProgramTraitSignature}
      {method : ProgramTraitMethodSignature}
      {parameter : TypeSystem.TypeParameterId}
      (signature_mem : signature ∈ context.signatures.traits)
      (trait_name_eq : signature.name = traitName)
      (parameters_eq : signature.parameters = [parameter])
      (method_unique :
        signature.methods.filter (fun candidate => candidate.name == methodName) =
          [method])
      (type_parameters_nil : method.typeParameters = [])
      (parameter_types_eq :
        method.parameterTypes.map
          (TypeSystem.ParameterSubstitution.apply [(parameter, operand)]) =
            parameterTypes)
      (return_types_eq :
        method.returnTypes.map
          (TypeSystem.ParameterSubstitution.apply [(parameter, operand)]) =
            returnTypes) :
      OperatorProfileInstantiates context traitName methodName operand
        parameterTypes returnTypes
        ({ trait := .declaration signature.id, subject := operand, arguments := [] } ::
          method.wherePredicates.map
            (ProgramPredicate.applyParameters [(parameter, operand)]))

/-- A trait's uniquely named method at one instantiation of all of the trait's
parameters, `subject` the first's and `arguments` the rest's, and of the
method's own type parameters, `methodArguments` in their order, as many as
they: the method's instantiated parameter and result types, and the
declaration-ordered primary and method predicates. It is
`OperatorProfileInstantiates` for a trait of any number of parameters, named by
its declaration. -/
inductive MethodProfileInstantiates
    (context : Context) (trait : Resolved.DeclarationId) (methodName : String)
    (subject : TypeSystem.Ty) (arguments methodArguments : List TypeSystem.Ty)
    (parameterTypes returnTypes : List TypeSystem.Ty) :
    List ProgramPredicate → Prop where
  | intro
      {signature : ProgramTraitSignature}
      {method : ProgramTraitMethodSignature}
      (signature_mem : signature ∈ context.signatures.traits)
      (trait_eq : signature.id = trait)
      (parameters_length : signature.parameters.length = arguments.length + 1)
      (method_unique :
        signature.methods.filter (fun candidate => candidate.name == methodName) =
          [method])
      (type_arguments_length : method.typeParameters.length = methodArguments.length)
      (parameter_types_eq :
        method.parameterTypes.map
          (TypeSystem.ParameterSubstitution.apply
            (signature.parameters.zip (subject :: arguments) ++
              method.typeParameters.zip methodArguments)) =
            parameterTypes)
      (return_types_eq :
        method.returnTypes.map
          (TypeSystem.ParameterSubstitution.apply
            (signature.parameters.zip (subject :: arguments) ++
              method.typeParameters.zip methodArguments)) =
            returnTypes) :
      MethodProfileInstantiates context trait methodName subject arguments
        methodArguments parameterTypes returnTypes
        ({ trait := .declaration trait, subject, arguments } ::
          method.wherePredicates.map
            (ProgramPredicate.applyParameters
              (signature.parameters.zip (subject :: arguments) ++
                method.typeParameters.zip methodArguments)))

/-- A method with no type parameters of its own has its profile at no type
arguments at the trait's instantiation alone, as it had before methods had type
parameters of their own. -/
theorem MethodProfileInstantiates.of_typeParameters_nil
    {context : Context} {trait : Resolved.DeclarationId} {methodName : String}
    {subject : TypeSystem.Ty} {arguments : List TypeSystem.Ty}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (signature_mem : signature ∈ context.signatures.traits)
    (trait_eq : signature.id = trait)
    (parameters_length : signature.parameters.length = arguments.length + 1)
    (method_unique :
      signature.methods.filter (fun candidate => candidate.name == methodName) =
        [method])
    (type_parameters_nil : method.typeParameters = []) :
    MethodProfileInstantiates context trait methodName subject arguments []
      (method.parameterTypes.map
        (TypeSystem.ParameterSubstitution.apply
          (signature.parameters.zip (subject :: arguments))))
      (method.returnTypes.map
        (TypeSystem.ParameterSubstitution.apply
          (signature.parameters.zip (subject :: arguments))))
      ({ trait := .declaration trait, subject, arguments } ::
        method.wherePredicates.map
          (ProgramPredicate.applyParameters
            (signature.parameters.zip (subject :: arguments)))) := by
  have profile := MethodProfileInstantiates.intro (context := context)
    (methodName := methodName) (subject := subject) (methodArguments := [])
    signature_mem trait_eq parameters_length method_unique
    (by simp [type_parameters_nil]) rfl rfl
  simpa only [List.zip_nil_right, List.append_nil] using profile

/-- Complete unary source-operator typing, including exact evidence IDs. -/
inductive UnaryOperatorHasType (context : Context) :
    Syntax.UnaryOp → TypeSystem.Ty → TypeSystem.Ty →
      List RequirementId → Prop where
  | logicalNot : UnaryOperatorHasType context .logicalNot .bool .bool []
  | wordBitNot : UnaryOperatorHasType context .bitNot .word .word []
  | integerBitNot : UnaryOperatorHasType context .bitNot .integer .integer []
  /-- `~` on the fixed-width integer types where it is Word's. -/
  | fixedBitNot {type : TypeSystem.FixedInteger} (kind : FixedWordBitNot type) :
      UnaryOperatorHasType context .bitNot (.fixed type) (.fixed type) []
  /-- `~` on the unsigned fixed-width integer types below 256 bits. -/
  | fixedNarrowBitNot {operator : Syntax.UnaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedNarrowBitNot type operator) :
      UnaryOperatorHasType context operator (.fixed type) (.fixed type) []
  | trait
      {operator : Syntax.UnaryOp}
      {traitName methodName : String}
      {operand result : TypeSystem.Ty}
      {predicates : List ProgramPredicate}
      {requirements : List RequirementId}
      (dispatch : UnaryTraitDispatch operator traitName methodName)
      (profile : OperatorProfileInstantiates context traitName methodName
        operand [operand] [result] predicates)
      (evidence : RequirementSequenceProves context requirements predicates) :
      UnaryOperatorHasType context operator operand result requirements

/-- Complete binary source-operator typing, including exact evidence IDs. -/
inductive BinaryOperatorHasType (context : Context) :
    Syntax.BinaryOp → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty →
      List RequirementId → Prop where
  | wordArithmetic {operator : Syntax.BinaryOp}
      (kind : ArithmeticBinaryOperator operator) :
      BinaryOperatorHasType context operator .word .word .word []
  | integerArithmetic {operator : Syntax.BinaryOp}
      (kind : ArithmeticBinaryOperator operator) :
      BinaryOperatorHasType context operator .integer .integer .integer []
  /-- A shift of a Word by an amount of any shift-amount type. -/
  | wordShift {operator : Syntax.BinaryOp} {amountType : TypeSystem.Ty}
      (kind : ShiftBinaryOperator operator) (amount : ShiftAmountType amountType) :
      BinaryOperatorHasType context operator .word amountType .word []
  | wordUnchecked {operator : Syntax.BinaryOp}
      (kind : UncheckedBinaryOperator operator) :
      BinaryOperatorHasType context operator .word .word .word []
  | wordComparison {operator : Syntax.BinaryOp}
      (kind : ComparisonBinaryOperator operator) :
      BinaryOperatorHasType context operator .word .word .bool []
  | integerComparison {operator : Syntax.BinaryOp}
      (kind : ComparisonBinaryOperator operator) :
      BinaryOperatorHasType context operator .integer .integer .bool []
  | fixedComparison {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedWordComparison type operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) .bool []
  | fixedBitwise {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedWordBitwise type operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) (.fixed type) []
  /-- The orderings on the signed fixed-width integer types. -/
  | fixedSignedComparison {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedSignedComparison type operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) .bool []
  /-- Checked `+ - *` on the fixed-width integer types. -/
  | fixedArithmetic {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedCheckedArithmetic operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) (.fixed type) []
  /-- Checked `/ %` on the fixed-width integer types. -/
  | fixedDivision {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : FixedCheckedDivision operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) (.fixed type) []
  /-- Unchecked `+ - * / %` on the fixed-width integer types. -/
  | fixedUnchecked {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      (kind : UncheckedBinaryOperator operator) :
      BinaryOperatorHasType context operator (.fixed type) (.fixed type) (.fixed type) []
  /-- A shift of a fixed-width integer value by an amount of any shift-amount
  type: the result has the value's type. -/
  | fixedShift {operator : Syntax.BinaryOp} {type : TypeSystem.FixedInteger}
      {amountType : TypeSystem.Ty}
      (kind : ShiftBinaryOperator operator) (amount : ShiftAmountType amountType) :
      BinaryOperatorHasType context operator (.fixed type) amountType (.fixed type) []
  | booleanAnd :
      BinaryOperatorHasType context .logicalAnd .bool .bool .bool []
  | booleanOr :
      BinaryOperatorHasType context .logicalOr .bool .bool .bool []
  | trait
      {operator : Syntax.BinaryOp}
      {traitName methodName : String}
      {operand result : TypeSystem.Ty}
      {predicates : List ProgramPredicate}
      {requirements : List RequirementId}
      (dispatch : BinaryTraitDispatch operator traitName methodName)
      (profile : OperatorProfileInstantiates context traitName methodName
        operand [operand, operand] [result] predicates)
      (evidence : RequirementSequenceProves context requirements predicates) :
      BinaryOperatorHasType context operator operand operand result requirements

namespace UnaryOperatorHasType

theorem requirements_valid
    {context : Context} {operator : Syntax.UnaryOp}
    {operand result : TypeSystem.Ty} {requirements : List RequirementId}
    (typing : UnaryOperatorHasType context operator operand result requirements) :
    RequirementIdsValid context requirements := by
  cases typing with
  | logicalNot | wordBitNot | integerBitNot | fixedBitNot | fixedNarrowBitNot =>
      simp [RequirementIdsValid]
  | trait _ _ evidence => exact evidence.ids_valid

end UnaryOperatorHasType

namespace BinaryOperatorHasType

theorem requirements_valid
    {context : Context} {operator : Syntax.BinaryOp}
    {left right result : TypeSystem.Ty} {requirements : List RequirementId}
    (typing : BinaryOperatorHasType context operator left right result requirements) :
    RequirementIdsValid context requirements := by
  cases typing with
  | wordArithmetic | integerArithmetic | wordShift | wordUnchecked | wordComparison |
      integerComparison | fixedComparison | fixedBitwise | fixedSignedComparison | fixedArithmetic |
      fixedDivision | fixedUnchecked | fixedShift | booleanAnd | booleanOr =>
      simp [RequirementIdsValid]
  | trait _ _ evidence => exact evidence.ids_valid

end BinaryOperatorHasType

end Solcore.SourceSemantics
end

section
-- leanmerge: from Solcore.SourceSemantics.Patterns
/-!
Declarative typing for the flattened source-pattern carrier.

`MatchPatternInstruction` is a prefix program: constructor and tuple
instructions are followed by exactly the number of self-delimiting children
recorded at their root.  The mutually inductive judgments below consume that
program directly.  Consequently neither pattern inference nor the executable
pattern consumers occur in the specification.

The source carrier deliberately preserves groups and the outer spelling of a
constructor, but it does not retain the nested source terms below constructor
or tuple roots.  Therefore `MatchPatternSourceRepresents` can validate the
root spelling and arity while the instruction judgments validate the complete
nested semantic tree.  A future lossless nested source carrier can strengthen
that correspondence without changing prefix typing.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- A pattern binder is monomorphic at the matched value type, is a runtime
binder, and belongs to the declaration currently being checked when such a
declaration has been installed in the context. -/
structure PatternBinderValid (context : Context) (type : TypeSystem.Ty)
    (binder : TypedBinder) : Prop where
  scheme_eq : binder.scheme = .mono type
  runtime : binder.comptime = false
  wellFormed : ∀ declaration,
    context.currentDeclaration = some declaration →
      BinderWellFormed context declaration binder

/-- Stable identities and source spellings introduced by one pattern are both
pairwise distinct. -/
structure PatternBindersDistinct (binders : List TypedBinder) : Prop where
  ids : (binders.map (fun binder => binder.id)).Nodup
  names : (binders.map (fun binder => binder.name)).Nodup

mutual

  /-- Consume one well-typed self-delimiting pattern instruction and return
  its exact requirement IDs, binders, and unconsumed suffix. -/
  inductive PatternInstructionHasType (context : Context) :
      List MatchPatternInstruction → TypeSystem.Ty →
        List RequirementId → List TypedBinder →
          List MatchPatternInstruction → Prop where
    | wildcard {rest type} :
        PatternInstructionHasType context (.wildcard :: rest) type [] [] rest
    | integerLiteral
        {rest source resolution}
        (valid : IntegerLiteralValid context source resolution) :
        PatternInstructionHasType context
          (.integerLiteral source resolution :: rest)
          resolution.targetType [resolution.requirement] [] rest
    | binder
        {rest binder type}
        (valid : PatternBinderValid context type binder) :
        PatternInstructionHasType context (.binder binder :: rest)
          type [] [binder] rest
    | constructor
        {instructions rest instantiation argumentCount requirements binders}
        (valid : DataConstructorInstantiation.Admissible context instantiation)
        (arity : argumentCount = instantiation.payloadTypes.length)
        (arguments : PatternInstructionsHaveTypes context instructions
          instantiation.payloadTypes requirements binders rest) :
        PatternInstructionHasType context
          (.constructor instantiation argumentCount :: instructions)
          instantiation.resultType requirements binders rest
    | tuple
        {instructions rest elementCount elementTypes requirements binders}
        (arity : elementCount = elementTypes.length)
        (elements : PatternInstructionsHaveTypes context instructions
          elementTypes requirements binders rest) :
        PatternInstructionHasType context
          (.tuple elementCount :: instructions)
          (TypeSystem.Ty.productMany elementTypes) requirements binders rest
    /-- `uint256(p)` at `uint256`, with `p` at `word`. -/
    | uint256Word
        {instructions rest requirements binders}
        (argument : PatternInstructionsHaveTypes context instructions
          [TypeSystem.Ty.word] requirements binders rest) :
        PatternInstructionHasType context (.uint256Word :: instructions)
          (TypeSystem.Ty.fixed .uint256) requirements binders rest
    /-- `true` or `false` at `bool`, with no requirement and no binder. -/
    | boolLiteral {rest value} :
        PatternInstructionHasType context (.boolLiteral value :: rest)
          TypeSystem.Ty.bool [] [] rest

  /-- Consume a source-ordered sequence of pattern trees at the corresponding
  source types.  Requirements and binders are concatenated in that same order. -/
  inductive PatternInstructionsHaveTypes (context : Context) :
      List MatchPatternInstruction → List TypeSystem.Ty →
        List RequirementId → List TypedBinder →
          List MatchPatternInstruction → Prop where
    | nil {instructions} :
        PatternInstructionsHaveTypes context instructions [] [] [] instructions
    | cons
        {instructions afterHead rest type types
          headRequirements tailRequirements headBinders tailBinders}
        (head : PatternInstructionHasType context instructions type
          headRequirements headBinders afterHead)
        (tail : PatternInstructionsHaveTypes context afterHead types
          tailRequirements tailBinders rest) :
        PatternInstructionsHaveTypes context instructions (type :: types)
          (headRequirements ++ tailRequirements)
          (headBinders ++ tailBinders) rest

end

/-- Reconstitute the complete prefix program represented by a root
resolution. -/
def matchPatternResolutionInstructions :
    MatchPatternResolution → Nat → List MatchPatternInstruction
  | .wildcard, _ => [.wildcard]
  | .integerLiteral source resolution, _ => [.integerLiteral source resolution]
  | .binder binder, _ => [.binder binder]
  | .constructor instantiation arguments, rootArity =>
      .constructor instantiation rootArity :: arguments
  | .tuple elements, rootArity => .tuple rootArity :: elements
  | .uint256Word argument, _ => .uint256Word :: argument
  | .boolLiteral value, _ => [.boolLiteral value]
  | .integerLiteralVia _ _ pattern, _ => pattern

/-- The root resolution is a complete, exactly consumed pattern program. -/
def MatchPatternResolutionHasType (context : Context)
    (resolution : MatchPatternResolution) (type : TypeSystem.Ty)
    (requirements : List RequirementId) (binders : List TypedBinder)
    (rootArity : Nat) : Prop :=
  PatternInstructionHasType context
    (matchPatternResolutionInstructions resolution rootArity)
    type requirements binders []

/-- A constructor spelling selects the catalog constructor retained in its
instantiation.  Qualifier/import-path validity is established by the resolved
source layer; the current compact source carrier retains qualifier spellings
but not the resolution trace needed to restate that judgment here. -/
def ConstructorPatternSpellingValid (context : Context) (name : String)
    (instantiation : DataConstructorInstantiation) : Prop :=
  ∃ signature,
    signature ∈ context.signatures.dataTypes ∧
    ∃ constructor,
      constructor ∈ signature.constructors ∧
      constructor.id = instantiation.constructor ∧
      constructor.name = name

/-- Correspondence available from the compact source-pattern carrier to the
semantic root resolution.  Groups intentionally leave the resolution
unchanged. -/
inductive MatchPatternSourceRepresents (context : Context) :
    MatchPatternSource → MatchPatternResolution → Nat → Prop where
  | wildcard {span marker} :
      MatchPatternSourceRepresents context (.wildcard span marker) .wildcard 0
  | integerLiteral {span literal source resolution}
      (source_eq : literal.value = source) :
      MatchPatternSourceRepresents context (.integerLiteral span literal)
        (.integerLiteral source resolution) 0
  | binder {span name binder}
      (name_eq : binder.name = name) :
      MatchPatternSourceRepresents context (.binder span name) (.binder binder) 0
  | constructor
      {span leadingDot qualifiers name argumentCount instantiation arguments}
      (spelling : ConstructorPatternSpellingValid context name instantiation) :
      MatchPatternSourceRepresents context
        (.constructor span leadingDot qualifiers name argumentCount)
        (.constructor instantiation arguments) argumentCount
  | tuple {span elementCount elements} :
      MatchPatternSourceRepresents context (.tuple span elementCount)
        (.tuple elements) elementCount
  /-- `uint256(p)`: the one-argument spelling `uint256`, with no qualifier and
  no leading dot. -/
  | uint256Word {span argument} :
      MatchPatternSourceRepresents context (.constructor span none [] "uint256" 1)
        (.uint256Word argument) 1
  | group {span inner resolution rootArity}
      (inner_represents :
        MatchPatternSourceRepresents context inner resolution rootArity) :
      MatchPatternSourceRepresents context (.group span inner) resolution rootArity
  /-- `true` or `false`: a binder's spelling that names the boolean, as an
  expression's does. -/
  | boolLiteral {span name value}
      (spelling : name = boolPatternSpelling value) :
      MatchPatternSourceRepresents context (.binder span name) (.boolLiteral value) 0
  /-- `.true` or `.false`: the boolean's leading-dot spelling, with no qualifier and no
  arguments, as upstream reads a leading dot at `bool`. -/
  | leadingDotBool {span dot name value}
      (spelling : name = boolPatternSpelling value) :
      MatchPatternSourceRepresents context (.constructor span (some dot) [] name 0)
        (.boolLiteral value) 0
  /-- A bare name that names a constructor sharing its type's name, as upstream reads a bare
  `m` for `m.m`: the constructor, with no arguments. -/
  | sameNameConstructor {span name instantiation arguments}
      (spelling : ConstructorPatternSpellingValid context name instantiation) :
      MatchPatternSourceRepresents context (.binder span name)
        (.constructor instantiation arguments) 0
  /-- A numeric literal at a type with an `Int` implementation: the structural pattern of its
  label's value. That the pattern is the value of `fromInteger` on the literal is a premise of
  the program's admission (`Dynamic.LiteralLabelEvaluates`), not of this spelling. -/
  | integerLiteralVia {span literal source resolution pattern}
      (source_eq : literal.value = source) :
      MatchPatternSourceRepresents context (.integerLiteral span literal)
        (.integerLiteralVia source resolution pattern) 0

/-- Complete source-level pattern typing.  The result exposes binders so a
match-arm judgment can extend its lexical context without inspecting the
carrier. -/
structure TypedMatchPatternHasType (context : Context)
    (pattern : TypedMatchPattern) (type : TypeSystem.Ty)
    (binders : List TypedBinder) (rootArity : Nat) : Prop where
  type_eq : pattern.type = type
  source_represents :
    MatchPatternSourceRepresents context pattern.source pattern.resolution rootArity
  resolution_type : MatchPatternResolutionHasType context pattern.resolution
    type pattern.requirements binders rootArity
  binders_distinct : PatternBindersDistinct binders

/-- A closed validity view when a consumer does not need the binder list. -/
def TypedMatchPatternValid (context : Context)
    (pattern : TypedMatchPattern) : Prop :=
  ∃ binders rootArity,
    TypedMatchPatternHasType context pattern pattern.type binders rootArity

mutual

  /-- Declarative irrefutability for one prefix instruction.  Constructor and
  integer roots have no constructor, matching their refutable semantics. -/
  inductive PatternInstructionIrrefutable :
      List MatchPatternInstruction → List MatchPatternInstruction → Prop where
    | wildcard {rest} : PatternInstructionIrrefutable (.wildcard :: rest) rest
    | binder {rest binder} :
        PatternInstructionIrrefutable (.binder binder :: rest) rest
    | tuple {instructions rest elementCount}
        (elements : PatternInstructionsIrrefutable instructions elementCount rest) :
        PatternInstructionIrrefutable
          (.tuple elementCount :: instructions) rest
    | uint256Word {instructions rest}
        (argument : PatternInstructionsIrrefutable instructions 1 rest) :
        PatternInstructionIrrefutable (.uint256Word :: instructions) rest

  /-- Every pattern in a fixed-length prefix sequence is irrefutable. -/
  inductive PatternInstructionsIrrefutable :
      List MatchPatternInstruction → Nat → List MatchPatternInstruction → Prop where
    | zero {instructions} :
        PatternInstructionsIrrefutable instructions 0 instructions
    | succ {instructions afterHead rest count}
        (head : PatternInstructionIrrefutable instructions afterHead)
        (tail : PatternInstructionsIrrefutable afterHead count rest) :
        PatternInstructionsIrrefutable instructions (count + 1) rest

end

/-- A root pattern resolution is irrefutable exactly when its complete prefix
program has an irrefutability derivation consuming all instructions. -/
def MatchPatternResolutionIrrefutable
    (resolution : MatchPatternResolution) (rootArity : Nat) : Prop :=
  PatternInstructionIrrefutable
    (matchPatternResolutionInstructions resolution rootArity) []

/-- Source-connected irrefutability uses the retained root arity, which is
essential because tuple resolutions store a flat child stream. -/
def TypedMatchPatternIrrefutable (context : Context)
    (pattern : TypedMatchPattern) : Prop :=
  ∃ rootArity,
    MatchPatternSourceRepresents context pattern.source pattern.resolution
      rootArity ∧
    MatchPatternResolutionIrrefutable pattern.resolution rootArity

private theorem requirementIdsValid_append
    {context : Context} {left right : List RequirementId}
    (leftValid : RequirementIdsValid context left)
    (rightValid : RequirementIdsValid context right) :
    RequirementIdsValid context (left ++ right) := by
  intro id member
  simp only [List.mem_append] at member
  exact member.elim (leftValid id) (rightValid id)

namespace PatternInstructionHasType

/-- All requirement identities emitted by one typed pattern instruction are
independently valid. -/
theorem requirements_valid
    {context : Context} {instructions rest : List MatchPatternInstruction}
    {type : TypeSystem.Ty} {requirements : List RequirementId}
    {binders : List TypedBinder}
    (typing : PatternInstructionHasType context instructions type requirements
      binders rest) :
    RequirementIdsValid context requirements := by
  refine PatternInstructionHasType.rec
    (motive_1 := fun _ _ requirements _ _ _ =>
      RequirementIdsValid context requirements)
    (motive_2 := fun _ _ requirements _ _ _ =>
      RequirementIdsValid context requirements)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typing
  · intros
    simp [RequirementIdsValid]
  · intros
    intro id member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst id
    exact IntegerLiteralValid.requirement_valid (by assumption)
  · intros
    simp [RequirementIdsValid]
  · intros
    assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    simp [RequirementIdsValid]
  · intros
    simp [RequirementIdsValid]
  · intros
    apply requirementIdsValid_append <;> assumption

end PatternInstructionHasType

namespace PatternInstructionsHaveTypes

/-- A typed sequence likewise emits only valid requirement identities. -/
theorem requirements_valid
    {context : Context} {instructions rest : List MatchPatternInstruction}
    {types : List TypeSystem.Ty} {requirements : List RequirementId}
    {binders : List TypedBinder}
    (typing : PatternInstructionsHaveTypes context instructions types
      requirements binders rest) :
    RequirementIdsValid context requirements := by
  refine PatternInstructionsHaveTypes.rec
    (motive_1 := fun _ _ requirements _ _ _ =>
      RequirementIdsValid context requirements)
    (motive_2 := fun _ _ requirements _ _ _ =>
      RequirementIdsValid context requirements)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typing
  · intros
    simp [RequirementIdsValid]
  · intros
    intro id member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst id
    exact IntegerLiteralValid.requirement_valid (by assumption)
  · intros
    simp [RequirementIdsValid]
  · intros
    assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    simp [RequirementIdsValid]
  · intros
    simp [RequirementIdsValid]
  · intros
    apply requirementIdsValid_append <;> assumption

end PatternInstructionsHaveTypes

namespace TypedMatchPatternHasType

theorem requirements_valid
    {context : Context} {pattern : TypedMatchPattern}
    {type : TypeSystem.Ty} {binders : List TypedBinder} {rootArity : Nat}
    (typing :
      TypedMatchPatternHasType context pattern type binders rootArity) :
    RequirementIdsValid context pattern.requirements :=
  typing.resolution_type.requirements_valid

end TypedMatchPatternHasType

end Solcore.SourceSemantics
end

section
-- leanmerge: from Solcore.SourceSemantics.Places
/-!
Declarative typing for mutable source places and assignments.

The judgments are parameterized by expression typing.  Consequently this
module can state the place fragment without depending on the mutually
recursive whole-expression and whole-statement judgments.  Local lookup is
the resolved scope's first-match relation, and writable roots are deliberately
restricted to monomorphic schemes, matching the current executable profile.

Member names in `PlaceProjection.member` are retained for source diagnostics.
The semantic selection is its stable positional index.  Since the present
catalog has positional constructor payloads rather than named fields, the
member rule below conservatively requires that position to have one uniform
type in every constructor of the nominal data declaration.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics

open Frontend
open Frontend.SourceInference

/-- A lexical local may root a mutable place exactly when its first-match
scheme is monomorphic. -/
inductive WritableLocal (context : Context) :
    Resolved.LocalId → TypeSystem.Ty → Prop where
  | intro
      {id : Resolved.LocalId}
      {scheme : TypeSystem.Scheme}
      {type : TypeSystem.Ty}
      (lookup : context.LocalLookup id scheme)
      (scheme_well_formed : SchemeWellFormed context scheme)
      (quantified_eq : scheme.quantified = [])
      (body_eq : scheme.body = type) :
      WritableLocal context id type

namespace WritableLocal

/-- Expose the exact first-match scheme selected for a writable local. -/
theorem scheme
    {context : Context} {id : Resolved.LocalId} {type : TypeSystem.Ty}
    (writable : WritableLocal context id type) :
    ∃ scheme, context.LocalLookup id scheme ∧
      SchemeWellFormed context scheme ∧
      scheme.quantified = [] ∧ scheme.body = type := by
  cases writable with
  | intro lookup scheme_well_formed quantified_eq body_eq =>
      exact ⟨_, lookup, scheme_well_formed, quantified_eq, body_eq⟩

/-- A directly bound monomorphic local whose type is meaningful in the
admissible flexible scope is writable. -/
theorem withLocal_mono_admissible (context : Context) (id : Resolved.LocalId)
    (type : TypeSystem.Ty)
    (admissible : TypeAdmissible (context.withLocal id (.mono type)) type) :
    WritableLocal (context.withLocal id (.mono type)) id type := by
  exact .intro (.head) (SchemeWellFormed.monoAdmissible admissible) rfl rfl

/-- Closed monomorphic locals are a special case of flexible admissibility. -/
theorem withLocal_mono (context : Context) (id : Resolved.LocalId)
    (type : TypeSystem.Ty)
    (well_formed : TypeWellFormed (context.withLocal id (.mono type)) type) :
    WritableLocal (context.withLocal id (.mono type)) id type := by
  exact withLocal_mono_admissible context id type
    (TypeAdmissible.ofWellFormed well_formed)

/-- A writable root's monomorphic body is meaningful in the current admissible
flexible scope. -/
theorem type_admissible
    {context : Context} {id : Resolved.LocalId} {type : TypeSystem.Ty}
    (writable : WritableLocal context id type) :
    TypeAdmissible context type := by
  cases writable with
  | intro _ scheme_well_formed quantified_eq body_eq =>
      exact {
        binders := scheme_well_formed.binders
        typeWellScoped := by
          rw [← body_eq]
          simpa [quantified_eq] using scheme_well_formed.body
      }

end WritableLocal

/-- Positional member selection is catalog-backed and uniform across every
constructor.  Requiring a nonempty constructor list prevents the universal
condition from allowing arbitrary fields for an empty data declaration. -/
inductive UniformMemberProjection (context : Context) :
    TypeSystem.Ty → Nat → TypeSystem.Ty → Prop where
  | intro
      {base member : TypeSystem.Ty}
      {index : Nat}
      {dataType : ProgramDataSignature}
      {substitution : TypeSystem.ParameterSubstitution}
      (dataType_mem : dataType ∈ context.signatures.dataTypes)
      (substitution_exact :
        ParameterSubstitution.Exact substitution dataType.parameters)
      (base_eq : base = TypeSystem.Ty.nominal dataType.id
        (ParameterSubstitution.orderedArguments substitution
          dataType.parameters))
      (base_well_formed : TypeAdmissible context base)
      (member_well_formed : TypeAdmissible context member)
      (constructors_nonempty : dataType.constructors ≠ [])
      (member_uniform : ∀ constructor,
        constructor ∈ dataType.constructors →
          (constructor.payloadTypes.map
            (TypeSystem.ParameterSubstitution.apply substitution))[index]? =
              some member)
      /- The catalog-level projection is stable for every semantically valid
      constructor value at the same nominal base type.  This keeps the
      standalone judgment sound even when it is used with a forgeable Context
      before whole-program catalog uniqueness has been established. -/
      (valid_instantiations : ∀ instantiation,
        DataConstructorInstantiation.Admissible context instantiation →
        instantiation.resultType = base →
        instantiation.payloadTypes[index]? = some member) :
      UniformMemberProjection context base index member

namespace UniformMemberProjection

/-- A valid uniform projection records an admissible nominal base type. -/
theorem base_type_admissible
    {context : Context} {base member : TypeSystem.Ty} {index : Nat}
    (projection : UniformMemberProjection context base index member) :
    TypeAdmissible context base := by
  cases projection with
  | intro _ _ _ baseWellFormed => exact baseWellFormed

/-- A valid uniform projection records an admissible selected member type. -/
theorem member_type_admissible
    {context : Context} {base member : TypeSystem.Ty} {index : Nat}
    (projection : UniformMemberProjection context base index member) :
    TypeAdmissible context member := by
  cases projection with
  | intro _ _ _ _ memberWellFormed => exact memberWellFormed

/-- Any admissible constructor occurrence at the projected nominal base
exposes the same payload type at this position, independently of substitution
list order. -/
theorem admissible_payload
    {context : Context} {base member : TypeSystem.Ty} {index : Nat}
    (projection : UniformMemberProjection context base index member)
    {instantiation : DataConstructorInstantiation}
    (valid : DataConstructorInstantiation.Admissible context instantiation)
    (result_eq : instantiation.resultType = base) :
    instantiation.payloadTypes[index]? = some member := by
  cases projection with
  | intro _ _ _ _ _ _ _ valid_instantiations =>
      exact valid_instantiations instantiation valid result_eq

/-- Closed runtime constructor validity embeds into static use-site
admissibility. -/
theorem valid_payload
    {context : Context} {base member : TypeSystem.Ty} {index : Nat}
    (projection : UniformMemberProjection context base index member)
    {instantiation : DataConstructorInstantiation}
    (valid : DataConstructorInstantiation.Valid context instantiation)
    (result_eq : instantiation.resultType = base) :
    instantiation.payloadTypes[index]? = some member :=
  projection.admissible_payload valid.toAdmissible result_eq

end UniformMemberProjection

/-- Left-to-right typing of a retained place-projection path. -/
inductive ProjectionsHaveType
    (context : Context)
    (ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop) :
    TypeSystem.Ty → List PlaceProjection → TypeSystem.Ty → Prop where
  | nil (type : TypeSystem.Ty) :
      ProjectionsHaveType context ExpressionTyping type [] type
  | index
      {key : ExpressionId}
      {keyType valueType finalType : TypeSystem.Ty}
      {rest : List PlaceProjection}
      (key_type : ExpressionTyping key keyType)
      (rest_type : ProjectionsHaveType context ExpressionTyping
        valueType rest finalType) :
      ProjectionsHaveType context ExpressionTyping
        (.mapping keyType valueType) (.index key :: rest) finalType
  | member
      {name : String}
      {index : Nat}
      {baseType memberType finalType : TypeSystem.Ty}
      {rest : List PlaceProjection}
      (selected : UniformMemberProjection context baseType index memberType)
      (rest_type : ProjectionsHaveType context ExpressionTyping
        memberType rest finalType) :
      ProjectionsHaveType context ExpressionTyping baseType
        (.member name index :: rest) finalType

namespace ProjectionsHaveType

/-- An empty projection path preserves its input type. -/
theorem nil_iff
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {source target : TypeSystem.Ty} :
    ProjectionsHaveType context ExpressionTyping source [] target ↔
      target = source := by
  constructor
  · intro typing
    cases typing
    rfl
  · rintro rfl
    exact .nil _

/-- The first mapping projection types its key at the mapping key type. -/
theorem index_head
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {key : ExpressionId}
    {keyType valueType finalType : TypeSystem.Ty}
    {rest : List PlaceProjection}
    (typing : ProjectionsHaveType context ExpressionTyping
      (.mapping keyType valueType) (.index key :: rest) finalType) :
    ExpressionTyping key keyType ∧
      ProjectionsHaveType context ExpressionTyping
        valueType rest finalType := by
  cases typing with
  | index key_type rest_type => exact ⟨key_type, rest_type⟩

/-- A retained member head has a catalog-backed uniform positional field,
independently of the diagnostic name carried by the projection. -/
theorem member_head
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {baseType finalType : TypeSystem.Ty}
    {name : String} {index : Nat}
    {rest : List PlaceProjection}
    (typing : ProjectionsHaveType context ExpressionTyping baseType
      (.member name index :: rest) finalType) :
    ∃ memberType,
      UniformMemberProjection context baseType index memberType ∧
      ProjectionsHaveType context ExpressionTyping
        memberType rest finalType := by
  cases typing with
  | member selected rest_type => exact ⟨_, selected, rest_type⟩

end ProjectionsHaveType

/-- A retained place begins at a writable local, follows a well-typed
projection path, and records exactly the path's final type. -/
inductive PlaceHasType
    (context : Context)
    (ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop) :
    PlaceResolution → TypeSystem.Ty → Prop where
  | intro
      {place : PlaceResolution}
      {rootType finalType : TypeSystem.Ty}
      (root_type : WritableLocal context place.root rootType)
      (projections_type : ProjectionsHaveType context ExpressionTyping
        rootType place.projections finalType)
      (stored_type_eq : place.type = finalType) :
      PlaceHasType context ExpressionTyping place finalType

namespace PlaceHasType

/-- The external result of place typing is the authoritative retained type. -/
theorem type_eq
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {place : PlaceResolution} {type : TypeSystem.Ty}
    (typing : PlaceHasType context ExpressionTyping place type) :
    place.type = type := by
  cases typing with
  | intro _ _ stored_type_eq => exact stored_type_eq

/-- Invert a place judgment to its monomorphic root and complete projection
derivation. -/
theorem components
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {place : PlaceResolution} {type : TypeSystem.Ty}
    (typing : PlaceHasType context ExpressionTyping place type) :
    ∃ rootType,
      WritableLocal context place.root rootType ∧
      ProjectionsHaveType context ExpressionTyping
        rootType place.projections type := by
  cases typing with
  | intro root_type projections_type stored_type_eq =>
      subst stored_type_eq
      exact ⟨_, root_type, projections_type⟩

end PlaceHasType

/-- The compound assignment spellings that are the homogeneous Word operation
at a Word target. The shifts have their own rule (`AssignmentHasType.shiftCompound`),
since a shift's amount has its own type. -/
inductive WordCompoundAssignmentOperator : Syntax.ValueAssignOp → Prop where
  | add : WordCompoundAssignmentOperator .add
  | subtract : WordCompoundAssignmentOperator .subtract
  | multiply : WordCompoundAssignmentOperator .multiply
  | divide : WordCompoundAssignmentOperator .divide
  | modulo : WordCompoundAssignmentOperator .modulo
  | bitAnd : WordCompoundAssignmentOperator .bitAnd
  | bitXor : WordCompoundAssignmentOperator .bitXor
  | bitOr : WordCompoundAssignmentOperator .bitOr
  | uncheckedAdd : WordCompoundAssignmentOperator .uncheckedAdd
  | uncheckedSubtract : WordCompoundAssignmentOperator .uncheckedSubtract
  | uncheckedMultiply : WordCompoundAssignmentOperator .uncheckedMultiply
  | uncheckedDivide : WordCompoundAssignmentOperator .uncheckedDivide
  | uncheckedModulo : WordCompoundAssignmentOperator .uncheckedModulo

/-- The compound assignments on a fixed-width integer target: those whose
binary operator is a builtin there, so compound assignment takes the target's
type. `+= -= *= /= %=` are checked, their unchecked forms in a block wrap to
the type's width, and `&= |= ^=` are Word's. -/
inductive FixedCompoundAssignmentOperator : Syntax.ValueAssignOp → Prop where
  | add : FixedCompoundAssignmentOperator .add
  | subtract : FixedCompoundAssignmentOperator .subtract
  | multiply : FixedCompoundAssignmentOperator .multiply
  | divide : FixedCompoundAssignmentOperator .divide
  | modulo : FixedCompoundAssignmentOperator .modulo
  | bitAnd : FixedCompoundAssignmentOperator .bitAnd
  | bitXor : FixedCompoundAssignmentOperator .bitXor
  | bitOr : FixedCompoundAssignmentOperator .bitOr
  | uncheckedAdd : FixedCompoundAssignmentOperator .uncheckedAdd
  | uncheckedSubtract : FixedCompoundAssignmentOperator .uncheckedSubtract
  | uncheckedMultiply : FixedCompoundAssignmentOperator .uncheckedMultiply
  | uncheckedDivide : FixedCompoundAssignmentOperator .uncheckedDivide
  | uncheckedModulo : FixedCompoundAssignmentOperator .uncheckedModulo

/-- The compound assignments whose meaning on a fixed-width integer target is
the type's own, not Word's: checked `+= -= *= /= %=`, their unchecked forms,
which wrap to the type's width, and `<<= >>=`, which are the type's shifts. -/
inductive FixedCheckedCompound : Syntax.ValueAssignOp → Prop where
  | add : FixedCheckedCompound .add
  | subtract : FixedCheckedCompound .subtract
  | multiply : FixedCheckedCompound .multiply
  | divide : FixedCheckedCompound .divide
  | modulo : FixedCheckedCompound .modulo
  | shiftLeft : FixedCheckedCompound .shiftLeft
  | shiftRight : FixedCheckedCompound .shiftRight
  | uncheckedAdd : FixedCheckedCompound .uncheckedAdd
  | uncheckedSubtract : FixedCheckedCompound .uncheckedSubtract
  | uncheckedMultiply : FixedCheckedCompound .uncheckedMultiply
  | uncheckedDivide : FixedCheckedCompound .uncheckedDivide
  | uncheckedModulo : FixedCheckedCompound .uncheckedModulo

/-- `<<=` and `>>=`, whose amount has its own type. -/
inductive ShiftCompoundAssignmentOperator : Syntax.ValueAssignOp → Prop where
  | shiftLeft : ShiftCompoundAssignmentOperator .shiftLeft
  | shiftRight : ShiftCompoundAssignmentOperator .shiftRight

/-- A shift's value type, which is its result's: `word` or one of the twelve
fixed-width integer types. -/
inductive ShiftValueType : TypeSystem.Ty → Prop where
  | word : ShiftValueType .word
  | fixed (type : TypeSystem.FixedInteger) : ShiftValueType (.fixed type)

/-- The index type of a memory array read: `word` or one of the twelve
fixed-width integer types, which upstream's read takes as `Typedef<word>`. -/
inductive ArrayIndexType : TypeSystem.Ty → Prop where
  | word : ArrayIndexType .word
  | fixed (type : TypeSystem.FixedInteger) : ArrayIndexType (.fixed type)

/-- The element type of a memory array or of a slice: an array's element, or a
slice's base's. -/
inductive ViewElement : TypeSystem.Ty → TypeSystem.Ty → Prop where
  | array (element : TypeSystem.Ty) : ViewElement (TypeSystem.Ty.array element) element
  | slice {base element : TypeSystem.Ty} (inner : ViewElement base element) :
      ViewElement (TypeSystem.Ty.arraySlice base) element

/-- The element that `Ty.viewElement?` finds is the view's element. -/
theorem ViewElement.of_viewElement? :
    ∀ {type element : TypeSystem.Ty}, type.viewElement? = some element →
      ViewElement type element := by
  intro type
  induction type with
  | application head argument _ argumentIH =>
      intro element found
      cases head with
      | constructor constructor =>
          cases constructor with
          | builtin builtin =>
              cases builtin <;> simp only [TypeSystem.Ty.viewElement?, reduceCtorEq] at found
              · cases found
                exact .array _
              · exact .slice (argumentIH found)
          | declaration _ => simp [TypeSystem.Ty.viewElement?] at found
      | _ => simp [TypeSystem.Ty.viewElement?] at found
  | _ => intro element found; simp [TypeSystem.Ty.viewElement?] at found

/-- A rigid substitution keeps a view's element. -/
theorem ViewElement.applyParameters (substitution : TypeSystem.ParameterSubstitution)
    {view element : TypeSystem.Ty} (found : ViewElement view element) :
    ViewElement (substitution.apply view) (substitution.apply element) := by
  induction found with
  | array element => exact .array (substitution.apply element)
  | slice _ inner => exact .slice inner

/-- A flexible substitution keeps a view's element. -/
theorem ViewElement.applySubstitution (substitution : TypeSystem.Substitution)
    {view element : TypeSystem.Ty} (found : ViewElement view element) :
    ViewElement (substitution.apply view) (substitution.apply element) := by
  induction found with
  | array element => exact .array (substitution.apply element)
  | slice _ inner => exact .slice inner

/-- The operand type of a compound assignment: Word's operators at a Word
target, or the fixed-width ones at a target of a fixed-width integer type. -/
inductive CompoundAssignmentTyping : Syntax.ValueAssignOp → TypeSystem.Ty → Prop where
  | word {operator : Syntax.ValueAssignOp} (kind : WordCompoundAssignmentOperator operator) :
      CompoundAssignmentTyping operator .word
  | fixed {operator : Syntax.ValueAssignOp} {type : TypeSystem.FixedInteger}
      (kind : FixedCompoundAssignmentOperator operator) :
      CompoundAssignmentTyping operator (.fixed type)

/-- A value assignment validates its place and right-hand occurrence.  Plain
assignment is homogeneous at any place type; compound forms are homogeneous at
Word or at a fixed-width integer type.  Neither form owns trait requirements in
this runtime profile. -/
inductive AssignmentHasType
    (context : Context)
    (ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop) :
    AssignmentResolution → Syntax.ValueAssignOp → ExpressionId → Prop where
  | equal
      {assignment : AssignmentResolution}
      {value : ExpressionId}
      {type : TypeSystem.Ty}
      (target_type : PlaceHasType context ExpressionTyping assignment.target type)
      (value_type : ExpressionTyping value type)
      (requirements_eq : assignment.requirements = []) :
      AssignmentHasType context ExpressionTyping assignment .equal value
  | wordCompound
      {assignment : AssignmentResolution}
      {operator : Syntax.ValueAssignOp}
      {value : ExpressionId}
      (operator_kind : WordCompoundAssignmentOperator operator)
      (target_type : PlaceHasType context ExpressionTyping
        assignment.target .word)
      (value_type : ExpressionTyping value .word)
      (requirements_eq : assignment.requirements = []) :
      AssignmentHasType context ExpressionTyping assignment operator value
  | fixedCompound
      {assignment : AssignmentResolution}
      {operator : Syntax.ValueAssignOp}
      {value : ExpressionId}
      {type : TypeSystem.FixedInteger}
      (operator_kind : FixedCompoundAssignmentOperator operator)
      (target_type : PlaceHasType context ExpressionTyping
        assignment.target (.fixed type))
      (value_type : ExpressionTyping value (.fixed type))
      (requirements_eq : assignment.requirements = []) :
      AssignmentHasType context ExpressionTyping assignment operator value
  /-- `<<=` and `>>=`: the target is the shift's value, and the right-hand side
  its amount, at an amount type of its own (upstream's `x = x << n`). -/
  | shiftCompound
      {assignment : AssignmentResolution}
      {operator : Syntax.ValueAssignOp}
      {value : ExpressionId}
      {targetType amountType : TypeSystem.Ty}
      (operator_kind : ShiftCompoundAssignmentOperator operator)
      (target_type : PlaceHasType context ExpressionTyping
        assignment.target targetType)
      (target_kind : ShiftValueType targetType)
      (value_type : ExpressionTyping value amountType)
      (amount : ShiftAmountType amountType)
      (requirements_eq : assignment.requirements = []) :
      AssignmentHasType context ExpressionTyping assignment operator value

namespace AssignmentHasType

/-- Assignments in the current runtime profile own no requirement IDs. -/
theorem requirements_empty
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {assignment : AssignmentResolution}
    {operator : Syntax.ValueAssignOp}
    {value : ExpressionId}
    (typing : AssignmentHasType context ExpressionTyping
      assignment operator value) :
    assignment.requirements = [] := by
  cases typing <;> assumption

/-- Plain and compound assignments other than the shifts type the right-hand
occurrence at the final place type; a shift types it at an amount type. -/
theorem operand_types
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {assignment : AssignmentResolution}
    {operator : Syntax.ValueAssignOp}
    {value : ExpressionId}
    (typing : AssignmentHasType context ExpressionTyping
      assignment operator value) :
    ∃ type valueType,
      PlaceHasType context ExpressionTyping assignment.target type ∧
      ExpressionTyping value valueType ∧
      (valueType = type ∨ ShiftAmountType valueType) := by
  cases typing with
  | equal target_type value_type => exact ⟨_, _, target_type, value_type, .inl rfl⟩
  | wordCompound _ target_type value_type =>
      exact ⟨.word, _, target_type, value_type, .inl rfl⟩
  | fixedCompound _ target_type value_type =>
      exact ⟨_, _, target_type, value_type, .inl rfl⟩
  | shiftCompound _ target_type _ value_type amount =>
      exact ⟨_, _, target_type, value_type, .inr amount⟩

end AssignmentHasType

/-- The target type of an in-place `~`, which upstream reads as `x = ~x`: `word`
or one of the twelve fixed-width integer types. -/
inductive BitNotTargetType : TypeSystem.Ty → Prop where
  | word : BitNotTargetType .word
  | fixed (type : TypeSystem.FixedInteger) : BitNotTargetType (.fixed type)

/-- Bit-not assignment is valid at a place of a bit-not target type and, like
the other current assignment forms, owns no requirements. -/
inductive BitNotAssignmentValid
    (context : Context)
    (ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop) :
    AssignmentResolution → Prop where
  | intro
      {assignment : AssignmentResolution} {targetType : TypeSystem.Ty}
      (target_type : PlaceHasType context ExpressionTyping
        assignment.target targetType)
      (target_kind : BitNotTargetType targetType)
      (requirements_eq : assignment.requirements = []) :
      BitNotAssignmentValid context ExpressionTyping assignment

namespace BitNotAssignmentValid

theorem requirements_empty
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {assignment : AssignmentResolution}
    (valid : BitNotAssignmentValid context ExpressionTyping assignment) :
    assignment.requirements = [] := by
  cases valid
  assumption

theorem target_typed
    {context : Context}
    {ExpressionTyping : ExpressionId → TypeSystem.Ty → Prop}
    {assignment : AssignmentResolution}
    (valid : BitNotAssignmentValid context ExpressionTyping assignment) :
    ∃ type, PlaceHasType context ExpressionTyping assignment.target type ∧
      BitNotTargetType type := by
  cases valid with
  | intro target_type target_kind _ => exact ⟨_, target_type, target_kind⟩

end BitNotAssignmentValid

end Solcore.SourceSemantics
end
