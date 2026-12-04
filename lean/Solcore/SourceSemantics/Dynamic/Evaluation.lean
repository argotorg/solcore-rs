import Solcore.SourceSemantics.Program
import Solcore.SourceSemantics.Instantiation
import Solcore.SourceSemantics.Dynamic.Typing
import Solcore.SourceSemantics.Dynamic.Evidence
import Solcore.SourceSemantics.Dynamic.GeneralizedClosure
import Solcore.SourceSemantics.Dynamic.Primitive
import Solcore.SourceSemantics.Dynamic.Place

/-!
# Big-step evaluation

The successful big-step semantics of expressions, statements, calls and loops, and heap
initialization. Main declarations: `Dynamic.ExpressionEvaluates`, `Dynamic.ExpressionFormEvaluates`,
`Dynamic.StatementExecutes`, `Dynamic.StatementsExecute`, `Dynamic.CallableApplies`,
`Dynamic.BodyInstance`.
-/

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.Evaluation
/-!
Fuel-free, declarative big-step dynamics for resolved source programs.

The judgments in this module consume forgeable occurrence tables.  Every
expression and statement step therefore carries an explicit table-membership
premise.  Generic calls use structural rigid-parameter substitution; they do
not invoke source inference, specialization discovery, or the executable
runtime.  Recursive calls and loops are represented by finite derivation
trees, rather than by an evaluator counter.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open Frontend
open Frontend.SourceInference
open TypeSystem

/-- A rigidly instantiated dynamic view of one generic declaration body.
Lexical generalized-initializer variables are closed at invocation, while the
body-wide residual occurrence scope remains open. -/
structure BodyInstance where
  context : Context
  source : TypedSource
  resultType : Ty
  deriving Repr

/-- Structural instantiation of a cataloged top-level function body. -/
inductive FunctionInstantiates (program : Program)
    (instantiation : DeclarationInstantiation) : BodyInstance → Prop where
  | intro
      {signature : ProgramFunctionSignature}
      {definition : FunctionDefinition}
      {bodyInstance : BodyInstance}
      (signature_mem : signature ∈ program.signatures.functions)
      (definition_mem : definition ∈ program.functions)
      (declaration_eq : instantiation.declaration = signature.id)
      (owner_eq : definition.body.owner = signature.id)
      (valid : SourceSemantics.DeclarationInstantiation.Valid
        (Context.ofSignatures program.signatures) instantiation)
      (source_eq : bodyInstance.source =
        StructuralSubstitution.applyTypedSource
          instantiation.parameterSubstitution definition.body.source)
      (result_eq : bodyInstance.resultType =
        instantiation.parameterSubstitution.apply definition.body.resultType)
      (context_eq : bodyInstance.context =
        declarationContext program.signatures definition.body.owner []
          instantiation.predicates
          (definition.body.solvedRequirements.map
            (StructuralSubstitution.applySolvedRequirement
              instantiation.parameterSubstitution))) :
      FunctionInstantiates program instantiation bodyInstance

/-- Exact implementation-method instantiation, including the owning trait: the
substitution covers the implementation's type parameters and then the method's
own. -/
inductive TraitMethodInstantiates (program : Program)
    (implementation : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature)
    (trait : ProgramTraitSignature)
    (definition : MethodDefinition)
    (substitution : ParameterSubstitution) : BodyInstance → Prop where
  | intro
      {bodyInstance : BodyInstance}
      (implementation_mem :
        implementation ∈ program.signatures.implementations)
      (method_mem : method ∈ implementation.methods)
      (trait_mem : trait ∈ program.signatures.traits)
      (trait_owner : method.traitMethod.trait = trait.id)
      (definition_mem : definition ∈ program.methods)
      (definition_id : definition.id = method.id)
      (owner_eq : definition.body.owner = implementation.id)
      (substitution_exact :
        SourceSemantics.ParameterSubstitution.Exact substitution
          (implementation.parameters ++ method.typeParameters))
      (substitution_range :
        SourceSemantics.ParameterSubstitution.RangeWellFormed
          (Context.ofSignatures program.signatures) substitution)
      (source_eq : bodyInstance.source =
        StructuralSubstitution.applyTypedSource substitution
          definition.body.source)
      (result_eq : bodyInstance.resultType =
        substitution.apply definition.body.resultType)
      (context_eq : bodyInstance.context =
        declarationContext program.signatures definition.body.owner []
          ((methodAssumptions trait implementation method).map
            (ProgramPredicate.applyParameters substitution))
          (definition.body.solvedRequirements.map
            (StructuralSubstitution.applySolvedRequirement
              substitution))) :
      TraitMethodInstantiates program implementation method trait definition
        substitution bodyInstance

/-- Canonical source-order instantiation of an implementation head.  Exactness
excludes missing and unrelated parameters, while the key projection fixes the
otherwise extensionally irrelevant association-list order.  Whole-program
well-formedness separately requires every implementation parameter to occur in
the head, excluding phantom choices. -/
def ImplementationHeadDetermines
    (implementation : ProgramImplementationSignature)
    (goal : ProgramPredicate) (substitution : ParameterSubstitution) : Prop :=
  substitution.map Prod.fst = implementation.parameters ∧
    SourceSemantics.ParameterSubstitution.Exact substitution
      implementation.parameters ∧
    ProgramPredicate.applyParameters substitution implementation.head = goal

/-- A selected implementation method's instantiation: the implementation's type
parameters at `substitution`, what its head determines, and then the method's
own at the type arguments that a call of the method records, in order. At no
type arguments it is `substitution`. -/
def methodInstantiation (substitution : ParameterSubstitution)
    (method : ProgramImplMethodSignature) :
    List TypeSystem.Ty → ParameterSubstitution
  | [] => substitution
  | methodArguments => substitution ++ method.typeParameters.zip methodArguments

theorem methodInstantiation_eq (substitution : ParameterSubstitution)
    (method : ProgramImplMethodSignature) (methodArguments : List TypeSystem.Ty) :
    methodInstantiation substitution method methodArguments =
      substitution ++ method.typeParameters.zip methodArguments := by
  cases methodArguments <;> simp [methodInstantiation]

/-- A retained primary requirement selects one exact source method body, at the
type arguments `methodArguments` that a call of the method records
(`methodInstantiation`). -/
inductive MethodSelected (program : Program) (context : Context)
    (callerEvidence : EvidenceEnvironment)
    (traitName methodName : String) (methodArguments : List TypeSystem.Ty) :
    List RequirementId → BodyInstance → EvidenceEnvironment → Prop where
  | intro
      {primary : RequirementId} {methodRequirements : List RequirementId}
      {goal : ProgramPredicate} {closedEvidence : TraitEvidence}
      {implementation : ProgramImplementationSignature}
      {method : ProgramImplMethodSignature}
      {trait : ProgramTraitSignature}
      {definition : MethodDefinition}
      {substitution : ParameterSubstitution}
      {bodyInstance : BodyInstance}
      {methodEvidence calleeEvidence : EvidenceEnvironment}
      (selects : RequirementSelectsMethod program context callerEvidence
        primary goal methodName definition closedEvidence)
      (closed_shape : ∃ premises,
        closedEvidence = .implementation goal
          (.declaration implementation.id) premises)
      (implementation_mem :
        implementation ∈ program.signatures.implementations)
      (trait_mem : trait ∈ program.signatures.traits)
      (trait_name : trait.name = traitName)
      (goal_trait : goal.trait = .declaration trait.id)
      (head_determined : ImplementationHeadDetermines implementation goal
        substitution)
      (method_mem : method ∈ implementation.methods)
      (method_name : method.name = methodName)
      (method_owner : method.traitMethod.trait = trait.id)
      (method_requirements : RequirementsProduceEnvironment context
        callerEvidence
        methodRequirements
        ((dispatchPredicates trait implementation method).map
          (ProgramPredicate.applyParameters
            (methodInstantiation substitution method methodArguments)))
        methodEvidence)
      (instantiates : TraitMethodInstantiates program implementation method
        trait definition (methodInstantiation substitution method methodArguments)
        bodyInstance)
      (callee_assembled : EvidenceEnvironment.AssembledFrom callerEvidence
        (closedEvidence :: methodEvidence.map Prod.snd)
        ((methodAssumptions trait implementation method).map
          (ProgramPredicate.applyParameters
            (methodInstantiation substitution method methodArguments)))
        calleeEvidence)
      (callee_covers : calleeEvidence.Covers bodyInstance.context) :
      MethodSelected program context callerEvidence traitName methodName
        methodArguments (primary :: methodRequirements) bodyInstance calleeEvidence

/-- A retained primary requirement selects one exact source method body at no
type arguments of a call's own: an operator's or a coercion's method, or a
called method with no type parameters of its own. -/
abbrev OperatorMethodSelected (program : Program) (context : Context)
    (callerEvidence : EvidenceEnvironment) (traitName methodName : String) :
    List RequirementId → BodyInstance → EvidenceEnvironment → Prop :=
  MethodSelected program context callerEvidence traitName methodName []

/-- Under typing, the method that a call's primary requirement selects belongs
to the call's trait, whatever name the selection gives that trait: the primary
requirement proves the profile's primary predicate, which names the trait, and
the selection's goal is that requirement's predicate. This is why a trait's
method called by its name (`ExpressionFormEvaluates.methodCall`) leaves the
selection's trait name free. -/
theorem MethodSelected.trait_of_methodProfile
    {program : Program} {context : Context}
    {callerEvidence calleeEvidence : EvidenceEnvironment}
    {traitName methodName : String} {trait : Resolved.DeclarationId}
    {subject : TypeSystem.Ty}
    {traitArguments typeArguments parameterTypes returnTypes : List TypeSystem.Ty}
    {predicates : List ProgramPredicate}
    {requirements : List RequirementId} {bodyInstance : BodyInstance}
    (ledger : RequirementIdsUnique context)
    (profile : MethodProfileInstantiates context trait methodName subject
      traitArguments typeArguments parameterTypes returnTypes predicates)
    (requirementsProve : RequirementSequenceProves context requirements
      predicates)
    (selected : MethodSelected program context callerEvidence traitName
      methodName typeArguments requirements bodyInstance calleeEvidence) :
    ∃ signature, signature ∈ program.signatures.traits ∧ signature.id = trait ∧
      signature.name = traitName := by
  cases profile
  cases selected with
  | @intro primary methodRequirements goal closedEvidence implementation method
      selectedTrait definition substitution _ methodEvidence _ selects
      closedShape implementationMem selectedTraitMem selectedTraitName
      goalTrait headDetermined methodMem methodNameEq methodOwner
      methodRequirementsProduce instantiates calleeAssembled calleeCovers =>
    have dynamicPrimary : RequirementProves context primary goal := by
      cases selects with
      | intro produces _ => exact produces.requirement_valid
    have primaryGoalEq : goal = {
        trait := .declaration trait
        subject := subject
        arguments := traitArguments
      } :=
      ledger.proves_predicate_eq dynamicPrimary requirementsProve.head
    have traitRefEq :=
      (congrArg (fun predicate : ProgramPredicate => predicate.trait)
        primaryGoalEq).symm.trans goalTrait
    injection traitRefEq with idEq
    exact ⟨selectedTrait, selectedTraitMem, idEq.symm, selectedTraitName⟩

/-- The implementation of the builtin `Int` that a literal's requirement selects
at a program's type, with the instance of its method `fromInteger`. It is the
selection of `OperatorMethodSelected` for the builtin trait, which no trait
signature declares: the method is named by the builtin, and the callee's
dictionary holds the implementation's and the method's `where` predicates, as
the builtin trait has none of its own (`MethodDefinition.Valid.builtinInt`). -/
inductive FromIntegerMethodSelected (program : Program) (context : Context)
    (callerEvidence : EvidenceEnvironment) (requirement : RequirementId)
    (target : Ty) : BodyInstance → EvidenceEnvironment → Prop where
  | intro
      {closedEvidence : TraitEvidence}
      {implementation : ProgramImplementationSignature}
      {method : ProgramImplMethodSignature}
      {definition : MethodDefinition}
      {substitution : ParameterSubstitution}
      {bodyInstance : BodyInstance}
      {calleeEvidence : EvidenceEnvironment}
      (selects : RequirementSelectsMethod program context callerEvidence
        requirement (ProgramSignatures.builtinIntPredicate target) "fromInteger"
        definition closedEvidence)
      (closed_shape : ∃ premises,
        closedEvidence = .implementation
          (ProgramSignatures.builtinIntPredicate target)
          (.declaration implementation.id) premises)
      (implementation_mem :
        implementation ∈ program.signatures.implementations)
      (head_determined : ImplementationHeadDetermines implementation
        (ProgramSignatures.builtinIntPredicate target) substitution)
      (method_mem : method ∈ implementation.methods)
      (method_name : method.name = "fromInteger")
      (definition_mem : definition ∈ program.methods)
      (definition_id : definition.id = method.id)
      (owner_eq : definition.body.owner = implementation.id)
      (substitution_range :
        SourceSemantics.ParameterSubstitution.RangeWellFormed
          (Context.ofSignatures program.signatures) substitution)
      (source_eq : bodyInstance.source =
        StructuralSubstitution.applyTypedSource substitution
          definition.body.source)
      (result_eq : bodyInstance.resultType =
        substitution.apply definition.body.resultType)
      (context_eq : bodyInstance.context =
        declarationContext program.signatures definition.body.owner []
          ((implementation.wherePredicates ++ method.wherePredicates).map
            (ProgramPredicate.applyParameters substitution))
          (definition.body.solvedRequirements.map
            (StructuralSubstitution.applySolvedRequirement substitution)))
      (callee_assembled : EvidenceEnvironment.AssembledFrom callerEvidence
        [closedEvidence]
        ((implementation.wherePredicates ++ method.wherePredicates).map
          (ProgramPredicate.applyParameters substitution)) calleeEvidence)
      (callee_covers : calleeEvidence.Covers bodyInstance.context) :
      FromIntegerMethodSelected program context callerEvidence requirement target
        bodyInstance calleeEvidence

/-- Statement-only root extraction. -/
inductive StatementRoots : List NodeId → List StatementId → Prop where
  | nil : StatementRoots [] []
  | cons {id : StatementId} {roots : List NodeId}
      {statements : List StatementId}
      (tail : StatementRoots roots statements) :
      StatementRoots (.statement id :: roots) (id :: statements)

/-- Allocate source binders left-to-right, extending the lexical environment
with the most recent binder at the head. -/
inductive BindersAllocate : Environment → Heap →
    List TypedBinder → List Value → Environment → Heap → Prop where
  | nil (environment : Environment) (heap : Heap) :
      BindersAllocate environment heap [] [] environment heap
  | cons
      {environment finalEnvironment : Environment}
      {heap nextHeap finalHeap : Heap}
      {binder : TypedBinder} {binders : List TypedBinder}
      {value : Value} {values : List Value} {location : Location}
      (allocation : Heap.Allocates heap binder.scheme.body (some value)
        location nextHeap)
      (tail : BindersAllocate ((binder.id, location) :: environment) nextHeap
        binders values finalEnvironment finalHeap) :
      BindersAllocate environment heap (binder :: binders) (value :: values)
        finalEnvironment finalHeap

/-- Compound assignment reuses the selected pre-RHS leaf. -/
inductive AssignmentValueApplies : Syntax.ValueAssignOp →
    Option Value → Value → Value → Prop where
  | equal (previous : Option Value) (right : Value) :
      AssignmentValueApplies .equal previous right right
  | add {left right result : Value}
      (applies : BinaryPrimitiveApplies .add left right result) :
      AssignmentValueApplies .add (some left) right result
  | subtract {left right result : Value}
      (applies : BinaryPrimitiveApplies .subtract left right result) :
      AssignmentValueApplies .subtract (some left) right result
  | multiply {left right result : Value}
      (applies : BinaryPrimitiveApplies .multiply left right result) :
      AssignmentValueApplies .multiply (some left) right result
  | divide {left right result : Value}
      (applies : BinaryPrimitiveApplies .divide left right result) :
      AssignmentValueApplies .divide (some left) right result
  | modulo {left right result : Value}
      (applies : BinaryPrimitiveApplies .modulo left right result) :
      AssignmentValueApplies .modulo (some left) right result
  | bitAnd {left right result : Value}
      (applies : BinaryPrimitiveApplies .bitAnd left right result) :
      AssignmentValueApplies .bitAnd (some left) right result
  | bitXor {left right result : Value}
      (applies : BinaryPrimitiveApplies .bitXor left right result) :
      AssignmentValueApplies .bitXor (some left) right result
  | bitOr {left right result : Value}
      (applies : BinaryPrimitiveApplies .bitOr left right result) :
      AssignmentValueApplies .bitOr (some left) right result
  | shiftLeft {left right result : Value}
      (applies : BinaryPrimitiveApplies .shiftLeft left right result) :
      AssignmentValueApplies .shiftLeft (some left) right result
  | shiftRight {left right result : Value}
      (applies : BinaryPrimitiveApplies .shiftRight left right result) :
      AssignmentValueApplies .shiftRight (some left) right result
  | uncheckedAdd {left right result : Value}
      (applies : BinaryPrimitiveApplies .uncheckedAdd left right result) :
      AssignmentValueApplies .uncheckedAdd (some left) right result
  | uncheckedSubtract {left right result : Value}
      (applies : BinaryPrimitiveApplies .uncheckedSubtract left right result) :
      AssignmentValueApplies .uncheckedSubtract (some left) right result
  | uncheckedMultiply {left right result : Value}
      (applies : BinaryPrimitiveApplies .uncheckedMultiply left right result) :
      AssignmentValueApplies .uncheckedMultiply (some left) right result
  | uncheckedDivide {left right result : Value}
      (applies : BinaryPrimitiveApplies .uncheckedDivide left right result) :
      AssignmentValueApplies .uncheckedDivide (some left) right result
  | uncheckedModulo {left right result : Value}
      (applies : BinaryPrimitiveApplies .uncheckedModulo left right result) :
      AssignmentValueApplies .uncheckedModulo (some left) right result

/-- A value assignment at its target's static type: Word's, Integer's or plain
assignment where the meaning is that, and at a fixed-width integer target
checked `+= -= *= /= %=`, whose result is the exact one in the type's range,
their unchecked forms, which wrap, and `<<= >>=`, the type's shifts. -/
inductive CompoundAssignmentApplies (targetType : TypeSystem.Ty) :
    Syntax.ValueAssignOp → Option Value → Value → Value → Prop where
  | primitive {operator : Syntax.ValueAssignOp} {current : Option Value} {right result : Value}
      (plain : ∀ type, targetType = .fixed type → ¬ FixedCheckedCompound operator)
      (applies : AssignmentValueApplies operator current right result) :
      CompoundAssignmentApplies targetType operator current right result
  | add {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .add left right result) :
      CompoundAssignmentApplies targetType .add (some left) right result
  | subtract {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .subtract left right result) :
      CompoundAssignmentApplies targetType .subtract (some left) right result
  | multiply {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .multiply left right result) :
      CompoundAssignmentApplies targetType .multiply (some left) right result
  | divide {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .divide left right result) :
      CompoundAssignmentApplies targetType .divide (some left) right result
  | modulo {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .modulo left right result) :
      CompoundAssignmentApplies targetType .modulo (some left) right result
  | uncheckedAdd {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .uncheckedAdd left right result) :
      CompoundAssignmentApplies targetType .uncheckedAdd (some left) right result
  | uncheckedSubtract {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .uncheckedSubtract left right result) :
      CompoundAssignmentApplies targetType .uncheckedSubtract (some left) right result
  | uncheckedMultiply {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .uncheckedMultiply left right result) :
      CompoundAssignmentApplies targetType .uncheckedMultiply (some left) right result
  | uncheckedDivide {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .uncheckedDivide left right result) :
      CompoundAssignmentApplies targetType .uncheckedDivide (some left) right result
  | uncheckedModulo {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .uncheckedModulo left right result) :
      CompoundAssignmentApplies targetType .uncheckedModulo (some left) right result
  | shiftLeft {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .shiftLeft left right result) :
      CompoundAssignmentApplies targetType .shiftLeft (some left) right result
  | shiftRight {type : TypeSystem.FixedInteger} {left right result : Value}
      (target : targetType = .fixed type)
      (applies : FixedBinaryApplies type .shiftRight left right result) :
      CompoundAssignmentApplies targetType .shiftRight (some left) right result

namespace CompoundAssignmentApplies

/-- No checked compound assignment is plain assignment or at a Word target. -/
theorem plain_of_profile {targetType : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    (profile : operator = .equal ∨ targetType = .word) :
    ∀ type, targetType = .fixed type → ¬ FixedCheckedCompound operator := by
  intro type target checked
  rcases profile with rfl | rfl
  · cases checked
  · cases target

/-- Away from checked `+= -= *= /= %=` at a fixed-width integer target, the
relation is `AssignmentValueApplies`. -/
theorem eq_of_plain {targetType : TypeSystem.Ty} {operator : Syntax.ValueAssignOp}
    (plain : ∀ type, targetType = .fixed type → ¬ FixedCheckedCompound operator) :
    CompoundAssignmentApplies targetType operator = AssignmentValueApplies operator := by
  funext current right result
  apply propext
  constructor
  · intro applies
    cases applies with
    | primitive _ applies => exact applies
    | add target _ => exact absurd .add (plain _ target)
    | subtract target _ => exact absurd .subtract (plain _ target)
    | multiply target _ => exact absurd .multiply (plain _ target)
    | divide target _ => exact absurd .divide (plain _ target)
    | modulo target _ => exact absurd .modulo (plain _ target)
    | uncheckedAdd target _ => exact absurd .uncheckedAdd (plain _ target)
    | uncheckedSubtract target _ => exact absurd .uncheckedSubtract (plain _ target)
    | uncheckedMultiply target _ => exact absurd .uncheckedMultiply (plain _ target)
    | uncheckedDivide target _ => exact absurd .uncheckedDivide (plain _ target)
    | uncheckedModulo target _ => exact absurd .uncheckedModulo (plain _ target)
    | shiftLeft target _ => exact absurd .shiftLeft (plain _ target)
    | shiftRight target _ => exact absurd .shiftRight (plain _ target)
  · exact .primitive plain

end CompoundAssignmentApplies

/-- Bit-not assignment operates on the leaf snapshot captured by place
resolution. -/
inductive BitNotSnapshot : Option Value → Value → Prop where
  | word (value : Core.Word) :
      BitNotSnapshot (some (.word value)) (.word value.bitNot)
  | integer (value : Int) :
      BitNotSnapshot (some (.integer value)) (.integer (~~~value))

/-- In-place `~` at its target's static type, as upstream's `x = ~x` gives it:
Word's or Integer's `~` on the snapshot (`BitNotSnapshot`), except on `uint8` …
`uint128`, whose `~` keeps the low `N` bits (`FixedUnaryApplies`). -/
inductive BitNotAssignmentApplies (targetType : TypeSystem.Ty) : Option Value → Value → Prop where
  | primitive {current : Option Value} {result : Value}
      (plain : ∀ type, targetType = .fixed type → ¬ FixedNarrowBitNot type .bitNot)
      (applies : BitNotSnapshot current result) :
      BitNotAssignmentApplies targetType current result
  | narrow {type : TypeSystem.FixedInteger} {operand result : Value}
      (target : targetType = .fixed type)
      (applies : FixedUnaryApplies type .bitNot operand result) :
      BitNotAssignmentApplies targetType (some operand) result

namespace BitNotAssignmentApplies

/-- Away from `uint8` … `uint128` the relation is `BitNotSnapshot`. -/
theorem eq_of_plain {targetType : TypeSystem.Ty}
    (plain : ∀ type, targetType = .fixed type → ¬ FixedNarrowBitNot type .bitNot) :
    BitNotAssignmentApplies targetType = BitNotSnapshot := by
  funext current result
  apply propext
  constructor
  · intro applies
    cases applies with
    | primitive _ applies => exact applies
    | narrow target applies => exact absurd applies.kind (plain _ target)
  · exact .primitive plain

/-- At a `Word` target the relation is `BitNotSnapshot`. -/
theorem eq_word : BitNotAssignmentApplies .word = BitNotSnapshot :=
  eq_of_plain (fun _ target => by cases target)

end BitNotAssignmentApplies

/-- Restore a scoped control result to its entry environment. -/
def restoreControl (outer : Environment) : ControlOutcome → ControlOutcome
  | .fallthrough _ => .fallthrough outer
  | .returned value => .returned value
  | .breaking _ => .breaking outer
  | .continuing _ => .continuing outer
  | .fault reason => .fault reason

/-- Results which stop ordinary statement sequencing. -/
inductive TerminalControl : ControlOutcome → Prop where
  | returned (value : Value) : TerminalControl (.returned value)
  | breaking (environment : Environment) : TerminalControl (.breaking environment)
  | continuing (environment : Environment) : TerminalControl (.continuing environment)
  | fault (reason : SemanticFault) : TerminalControl (.fault reason)

/-- Ordinary occurrences place their own evidence before every output-path
requirement. -/
def OrdinaryRequirementLayout (requirements : List RequirementId)
    (coercions : List CoercionStep) (owned : List RequirementId) : Prop :=
  requirements = owned ++ coercionRequirementIds coercions

/-- Direct calls interleave selected-result coercions, declaration evidence,
and contextual-result coercions exactly as retained by source inference. -/
inductive DirectCallProducesEvidence (context : Context)
    (callerEvidence : EvidenceEnvironment)
    (requirements : List RequirementId) (coercions : List CoercionStep)
    (predicates : List ProgramPredicate) : EvidenceEnvironment → Prop where
  | intro
      {selected contextual : List CoercionStep}
      {signatureRequirements : List RequirementId}
      {calleeEvidence : EvidenceEnvironment}
      (coercions_eq : coercions = selected ++ contextual)
      (requirements_eq : requirements =
        coercionRequirementIds selected ++
          (signatureRequirements ++ coercionRequirementIds contextual))
      (produces : RequirementsProduceEnvironment context callerEvidence
        signatureRequirements predicates calleeEvidence) :
      DirectCallProducesEvidence context callerEvidence requirements coercions
        predicates calleeEvidence

/-- A closure invocation frame recovers the static source context needed to
interpret retained requirement identities and closes all of its generic
assumptions.  Dynamic dispatch only needs identity uniqueness here; evidence
validity is supplied by the typing derivation at each use site. -/
structure ClosureFrame (program : Program) (function : Closure) : Prop where
  signatures : function.context.signatures = program.signatures
  owner : function.context.currentDeclaration = some function.source.owner
  code : ClosureCodeValid function.context function
  requirements : RequirementIdsUnique function.context
  evidence_covers : function.evidence.Covers function.context

/-- `new T[](n)` panics with `0x41` from this length on, where std's
allocation check does (decision 2): `2^251 − 1`. -/
def newArrayLengthLimit : Nat := 2 ^ 251 - 1

/-- The element a new memory array of `element` holds at every index, and the
heap after it: zero for `word` and the twelve types, and for an array element a
reference to one fresh empty array, as std's `0x60` is. -/
inductive NewArrayDefault : Heap → TypeSystem.Ty → Value → Heap → Prop where
  | word (heap : Heap) : NewArrayDefault heap .word (.word Core.Word.zero) heap
  | fixed (heap : Heap) (type : TypeSystem.FixedInteger) :
      NewArrayDefault heap (.fixed type) (.word Core.Word.zero) heap
  | array {heap after : Heap} {inner : TypeSystem.Ty} {location : Location}
      (allocates : Heap.Allocates heap (TypeSystem.Ty.arrayObject inner)
        (some (.arrayObject inner [])) location after) :
      NewArrayDefault heap (TypeSystem.Ty.array inner) (.arrayRef inner location) after

/-- The length of a memory array or of a slice: the number of elements the
array's cell holds, or the slice's own length. -/
inductive ViewLength (heap : Heap) : Value → Nat → Prop where
  | array {element : TypeSystem.Ty} {location : Location} {cell : Cell}
      {elements : List Value}
      (read : Heap.Reads heap location cell)
      (stored : cell.value = some (.arrayObject element elements)) :
      ViewLength heap (.arrayRef element location) elements.length
  | slice {base : Value} {start length : Nat} :
      ViewLength heap (.arraySlice base start length) length

/-- The element at a position of a memory array or of a slice: the array cell's
element there, or, once the position is below a slice's length, its base's
element at the slice's start plus the position, as std's read through a slice
reads its base. -/
inductive ViewReads (heap : Heap) : Value → Nat → Value → Prop where
  | array {element : TypeSystem.Ty} {location : Location} {cell : Cell}
      {elements : List Value} {position : Nat} {value : Value}
      (read : Heap.Reads heap location cell)
      (stored : cell.value = some (.arrayObject element elements))
      (element_at : elements[position]? = some value) :
      ViewReads heap (.arrayRef element location) position value
  | slice {base : Value} {start length position : Nat} {value : Value}
      (within : position < length)
      (inner : ViewReads heap base (start + position) value) :
      ViewReads heap (.arraySlice base start length) position value

/-- A position from a memory array's length on, from a slice's length on, or
one that a slice's base has no element at. -/
inductive ViewOutOfBounds (heap : Heap) : Value → Nat → Prop where
  | array {element : TypeSystem.Ty} {location : Location} {cell : Cell}
      {elements : List Value} {position : Nat}
      (read : Heap.Reads heap location cell)
      (stored : cell.value = some (.arrayObject element elements))
      (out_of_bounds : elements.length ≤ position) :
      ViewOutOfBounds heap (.arrayRef element location) position
  | slice {base : Value} {start length position : Nat}
      (out_of_bounds : length ≤ position) :
      ViewOutOfBounds heap (.arraySlice base start length) position
  | inner {base : Value} {start length position : Nat}
      (within : position < length)
      (inner : ViewOutOfBounds heap base (start + position)) :
      ViewOutOfBounds heap (.arraySlice base start length) position

/-- The elements of a memory array or of a slice from a position on, `count` of
them in order, as std's `toArray` reads them. -/
inductive ViewCopies (heap : Heap) (view : Value) : Nat → Nat → List Value → Prop where
  | nil {position : Nat} : ViewCopies heap view position 0 []
  | cons {position count : Nat} {value : Value} {values : List Value}
      (reads : ViewReads heap view position value)
      (rest : ViewCopies heap view (position + 1) count values) :
      ViewCopies heap view position (count + 1) (value :: values)

/-- A slice's first and last positions in a base of `count` elements, from the
words its present bounds evaluate to: an absent start is 0 and an absent stop
is `count`, as std's `sliceFrom`, `sliceTo` and `sliceAll` fill them. -/
inductive SliceBounds (count : Nat) :
    Option ExpressionId → Option ExpressionId → List Value → Nat → Nat → Prop where
  | whole : SliceBounds count none none [] 0 count
  | suffix {start : ExpressionId} {first : Core.Word} :
      SliceBounds count (some start) none [.word first] first.val count
  | prefix {stop : ExpressionId} {last : Core.Word} :
      SliceBounds count none (some stop) [.word last] 0 last.val
  | range {start stop : ExpressionId} {first last : Core.Word} :
      SliceBounds count (some start) (some stop) [.word first, .word last] first.val
        last.val

/-- A selected match branch after its pattern bindings have been allocated. -/
inductive MatchBranchExecutes
    (ExecuteStatements : Environment → Heap →
      List StatementId → ControlOutcome → Heap → Prop)
    (entryEnvironment : Environment) :
    Heap → MatchCaseSelection → ControlOutcome → Heap → Prop where
  | arm
      {before bound final : Heap} {body : List StatementId}
      {bindings : List (TypedBinder × Value)}
      {binders : List TypedBinder} {values : List Value}
      {armEnvironment : Environment} {outcome : ControlOutcome}
      (binders_eq : binders = bindings.map Prod.fst)
      (values_eq : values = bindings.map Prod.snd)
      (allocate : BindersAllocate entryEnvironment before binders values
        armEnvironment bound)
      (execute : ExecuteStatements armEnvironment bound body outcome final) :
      MatchBranchExecutes ExecuteStatements entryEnvironment before
        (.arm body bindings) (restoreControl entryEnvironment outcome) final
  | default
      {before final : Heap} {body : List StatementId}
      {outcome : ControlOutcome}
      (execute : ExecuteStatements entryEnvironment before body outcome final) :
      MatchBranchExecutes ExecuteStatements entryEnvironment before
        (.default body) (restoreControl entryEnvironment outcome) final
  | noBranch {heap : Heap} :
      MatchBranchExecutes ExecuteStatements entryEnvironment heap
        .noBranch (.fallthrough entryEnvironment) heap

set_option maxHeartbeats 1200000 in
mutual

  /-- Evaluate one expression occurrence and then execute its retained output
  coercion path. -/
  inductive ExpressionEvaluates (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionId → Value → Heap → Prop where
    | intro
        {context : Context} {evidence : EvidenceEnvironment}
        {source : TypedSource} {environment : Environment}
        {before middle after : Heap} {id : ExpressionId}
        {node : ExpressionNode} {raw result : Value}
        (contains : ContainsExpression source id node)
        (form : ExpressionFormEvaluates program context evidence source
          environment before node.form node.requirements node.coercions raw middle)
        (coercions : CoercionPathExecutes program context evidence middle
          node.coercions raw result after) :
        ExpressionEvaluates program context evidence source environment before
          id result after
    | generalizedLocal
        {context : Context} {evidence : EvidenceEnvironment}
        {source : TypedSource} {environment : Environment}
        {before after : Heap} {id : ExpressionId}
        {node : ExpressionNode} {name : String} {binder : Resolved.LocalId}
        {owned : List RequirementId} {location : Location} {cell : Cell}
        {function : GeneralizedClosure} {substitution : Substitution}
        {produced : EvidenceEnvironment} {value : Value}
        (contains : ContainsExpression source id node)
        (form_eq : node.form = .reference name (.local binder))
        (layout : OrdinaryRequirementLayout node.requirements node.coercions
          owned)
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads before location cell)
        (descriptor : cell.generalized = some function)
        (context_fields : RuntimeContextFields function.definitionContext
          context)
        (instantiation : LocalSchemeRuntimeInstantiation context evidence
          function.binder node.rawType owned substitution produced)
        (coercions : CoercionPathExecutes program context evidence before
          node.coercions
          (.closure (function.instantiate substitution
            (produced ++ evidence.applySubstitution substitution)))
          value after) :
        ExpressionEvaluates program context evidence source environment before
          id value after

  /-- Raw evaluation of every resolved expression form. -/
  inductive ExpressionFormEvaluates (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionForm → List RequirementId →
        List CoercionStep → Value → Heap → Prop where
    | literal
        {context evidence source environment heap literal requirements coercions
          value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (constructs : LiteralConstructs literal value) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.literal literal) requirements coercions value heap
    | integerLiteral
        {context evidence source environment heap literal resolution requirements
          coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (constructs : ResolvedIntegerLiteralConstructs context literal resolution
          value) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.integerLiteral literal resolution) requirements coercions value heap
    | local
        {context evidence source environment heap name binder requirements coercions
          location cell value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads heap location cell)
        (descriptor_empty : cell.generalized = none)
        (initialized : cell.value = some value) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.reference name (.local binder)) requirements coercions value heap
    | localEmptyMapping
        {context evidence source environment before after name binder requirements
          coercions location cell keyType valueType}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (lookup : Environment.LooksUp environment binder location)
        (read : Heap.Reads before location cell)
        (descriptor_empty : cell.generalized = none)
        (type_eq : cell.type = .mapping keyType valueType)
        (empty : cell.value = none)
        (write : Heap.Writes before location
          (some (.mapping keyType valueType [])) after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.reference name (.local binder)) requirements coercions
          (.mapping keyType valueType []) after
    | declaration
        {context evidence source environment heap name instantiation requirements
          coercions owned produced}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (valid : SourceSemantics.DeclarationInstantiation.Valid
          context instantiation)
        (requirements_close : RequirementsProduceEnvironment context evidence owned
          instantiation.predicates produced) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.reference name (.declaration instantiation)) requirements coercions
          (.global ⟨instantiation, produced⟩) heap
    | builtinFunction
        {context evidence source environment heap name function requirements
          coercions}
        (layout : OrdinaryRequirementLayout requirements coercions []) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.reference name (.builtinFunction function)) requirements coercions
          (.builtin ⟨function⟩) heap
    | builtinBoolean
        {context evidence source environment heap name value requirements coercions}
        (layout : OrdinaryRequirementLayout requirements coercions []) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.reference name (.builtinBoolean value)) requirements coercions
          (.bool value) heap
    | group
        {context evidence source environment before after inner requirements
          coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (inner_evaluates : ExpressionEvaluates program context evidence source
          environment before inner value after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.group inner) requirements coercions value after
    | tuple
        {context evidence source environment before after elements requirements
          coercions values packed}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (elements_evaluate : ExpressionsEvaluate program context evidence source
          environment before elements values after)
        (pack : ValuesPack values packed) :
        ExpressionFormEvaluates program context evidence source environment before
          (.tuple elements) requirements coercions packed after
    | unary
        {context evidence source environment before middle after operator operand
          requirements coercions owned input output}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (operand_evaluates : ExpressionEvaluates program context evidence source
          environment before operand input middle)
        (applies : UnaryOperationApplies program context evidence middle operator
          (operandType? source operand) owned input output after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.unary operator operand) requirements coercions output after
    | binaryShortCircuit
        {context evidence source environment before after left operator right
          requirements coercions owned leftValue result}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (left_evaluates : ExpressionEvaluates program context evidence source
          environment before left leftValue after)
        (circuit : ShortCircuits operator leftValue result)
        (owned_empty : owned = []) :
        ExpressionFormEvaluates program context evidence source environment before
          (.binary left operator right) requirements coercions result after
    | binaryEvaluateRight
        {context evidence source environment before leftHeap rightHeap after
          left operator right requirements coercions owned leftValue rightValue
          result}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (left_evaluates : ExpressionEvaluates program context evidence source
          environment before left leftValue leftHeap)
        (evaluate_right : EvaluatesRightOperand operator leftValue)
        (right_evaluates : ExpressionEvaluates program context evidence source
          environment leftHeap right rightValue rightHeap)
        (applies : BinaryOperationApplies program context evidence rightHeap
          operator (operandType? source left) owned leftValue rightValue result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.binary left operator right) requirements coercions result after
    | conditionalTrue
        {context evidence source environment before middle after condition
          thenBranch elseBranch requirements coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) middle)
        (branch_evaluates : ExpressionEvaluates program context evidence source
          environment middle thenBranch value after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          value after
    | conditionalFalse
        {context evidence source environment before middle after condition
          thenBranch elseBranch requirements coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) middle)
        (branch_evaluates : ExpressionEvaluates program context evidence source
          environment middle elseBranch value after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.conditional condition thenBranch elseBranch) requirements coercions
          value after
    | lambda
        {context evidence source environment before after captured parameters
          returnType body requirements coercions}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (snapshot : EnvironmentCopies source environment before captured after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.lambda parameters returnType body) requirements coercions
          (.closure {
            parameters := parameters
            resultType := returnType
            body := body
            source := source
            captured := captured
            context := context
            evidence := evidence
          }) after
    | directCall
        {context evidence source environment before argumentsHeap after
          callee arguments instantiation requirements coercions argumentValues
          calleeEvidence result calleeNode name}
        (callee_contains : ContainsExpression source callee calleeNode)
        (callee_form : calleeNode.form =
          .reference name (.declaration instantiation))
        (callee_requirements : calleeNode.requirements = [])
        (callee_coercions : calleeNode.coercions = [])
        (valid : SourceSemantics.DeclarationInstantiation.Valid
          context instantiation)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (call_evidence : DirectCallProducesEvidence context evidence requirements
          coercions instantiation.predicates calleeEvidence)
        (applies : CallableApplies program context evidence calleeEvidence
          argumentsHeap (.global ⟨instantiation, calleeEvidence⟩)
          argumentValues result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.call callee arguments (.declaration instantiation)) requirements
          coercions result after
    | builtinCall
        {context evidence source environment before argumentsHeap after
          callee arguments function requirements coercions argumentValues result}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (applies : CallableApplies program context evidence [] argumentsHeap
          (.builtin ⟨function⟩) argumentValues result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.call callee arguments (.builtinFunction function)) requirements
          coercions result after
    | indirectCall
        {context evidence source environment before calleeHeap argumentHeap
          coercedHeap after callee arguments metadata requirements coercions
          callable argumentValues packed coerced appliedArguments result
          invocationEvidence}
        (requirements_eq : requirements =
          coercionRequirementIds metadata.argumentCoercions ++
            coercionRequirementIds coercions)
        (callee_evaluates : ExpressionEvaluates program context evidence source
          environment before callee callable calleeHeap)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment calleeHeap arguments argumentValues argumentHeap)
        (pack_before : ValuesPack argumentValues packed)
        (argument_coercions : CoercionPathExecutes program context evidence
          argumentHeap metadata.argumentCoercions packed coerced coercedHeap)
        (pack_after : ValuesPack appliedArguments coerced)
        (source_arity : arguments.length = metadata.argumentCount)
        (applied_arity : appliedArguments.length = metadata.argumentCount)
        (applies : CallableApplies program context evidence invocationEvidence coercedHeap
          callable appliedArguments result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.call callee arguments (.indirect metadata)) requirements coercions
          result after
    | constructor
        {context evidence source environment before after instantiation arguments
          requirements coercions values}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (valid : DataConstructorInstantiation.Valid context instantiation)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments values after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.constructor instantiation arguments) requirements coercions
          (.constructed instantiation values) after
    | member
        {context evidence source environment before after base name index
          requirements coercions instantiation arguments selected}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.constructed instantiation arguments) after)
        (selected_at : ValueAt arguments index selected) :
        ExpressionFormEvaluates program context evidence source environment before
          (.member base name index) requirements coercions selected after
    | proxy
        {context evidence source environment heap inner requirements coercions}
        (layout : OrdinaryRequirementLayout requirements coercions []) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.proxy inner) requirements coercions (.proxy inner) heap
    | indexFound
        {context evidence source environment before middle after base index
          requirements coercions keyType valueType entries key value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.mapping keyType valueType entries) middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index key after)
        (lookup : MappingLookup key entries value) :
        ExpressionFormEvaluates program context evidence source environment before
          (.index base index) requirements coercions value after
    | indexDefault
        {context evidence source environment before middle after base index
          requirements coercions keyType valueType entries key value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.mapping keyType valueType entries) middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index key after)
        (absent : MappingAbsent key entries)
        (defaulted : DefaultValue valueType value) :
        ExpressionFormEvaluates program context evidence source environment before
          (.index base index) requirements coercions value after
    /-- `new T[](n)` below the length limit allocates the array's cell with `n`
    copies of the default element. -/
    | newArray
        {context evidence source environment before middle defaulted after element
          length requirements coercions count zero location}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (length_evaluates : ExpressionEvaluates program context evidence source
          environment before length (.word count) middle)
        (fits : count.val < newArrayLengthLimit)
        (default : NewArrayDefault middle element zero defaulted)
        (allocates : Heap.Allocates defaulted (TypeSystem.Ty.arrayObject element)
          (some (.arrayObject element (List.replicate count.val zero))) location after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.newArray element length) requirements coercions
          (.arrayRef element location) after
    /-- A memory array's length is the number of elements its cell holds, and a
    slice's is its own. -/
    | arrayLength
        {context evidence source environment before after base requirements coercions
          baseValue count}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue after)
        (counted : ViewLength after baseValue count) :
        ExpressionFormEvaluates program context evidence source environment before
          (.arrayLength base) requirements coercions
          (.word (Core.Word.ofNatModulo count)) after
    /-- `a[i]` below the array's or the slice's length is its element `i`. The
    index is a word, as `word` and the twelve types are. -/
    | arrayIndex
        {context evidence source environment before middle after base index
          requirements coercions baseValue position value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (reads : ViewReads after baseValue position.val value) :
        ExpressionFormEvaluates program context evidence source environment before
          (.arrayIndex base index) requirements coercions value after
    /-- `[e₀, …, eₙ₋₁]` evaluates its elements from left to right, then allocates
    the array's cell holding them. -/
    | arrayLiteral
        {context evidence source environment before middle after element elements
          requirements coercions values location}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (elements_evaluate : ExpressionsEvaluate program context evidence source
          environment before elements values middle)
        (allocates : Heap.Allocates middle (TypeSystem.Ty.arrayObject element)
          (some (.arrayObject element values)) location after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.arrayLiteral element elements) requirements coercions
          (.arrayRef element location) after
    /-- A slice evaluates its base, then its present bounds from left to right,
    and holds the base from its first position on, up to its last, once
    `first ≤ last ≤ length`, as std's `sliceRange` does. -/
    | arraySlice
        {context evidence source environment before middle after base start stop
          requirements coercions baseValue bounds count first last}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base baseValue middle)
        (bounds_evaluate : ExpressionsEvaluate program context evidence source
          environment middle (start.toList ++ stop.toList) bounds after)
        (counted : ViewLength after baseValue count)
        (chosen : SliceBounds count start stop bounds first last)
        (ordered : first ≤ last)
        (within : last ≤ count) :
        ExpressionFormEvaluates program context evidence source environment before
          (.arraySlice base start stop) requirements coercions
          (.arraySlice baseValue first (last - first)) after
    /-- `toArray(s)` reads the slice's elements in order, then allocates a fresh
    array's cell holding them, as std's `toArray` copies them into `newArray(n)`:
    no element can observe the fresh cell, so where the allocation falls changes
    no result. -/
    | toArray
        {context evidence source environment before middle after element slice
          requirements coercions view start length values location}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (slice_evaluates : ExpressionEvaluates program context evidence source
          environment before slice (.arraySlice view start length) middle)
        (copies : ViewCopies middle (.arraySlice view start length) 0 length values)
        (allocates : Heap.Allocates middle (TypeSystem.Ty.arrayObject element)
          (some (.arrayObject element values)) location after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.toArray element slice) requirements coercions (.arrayRef element location) after
    /-- `lidx(a, i)` below the array's length is a memref to its element `i`, as
    std's `LValueIdxAccess` checks the index once and gives `memref(p + 32 + 32·i)`.
    The index is a word, as `word` and the twelve types are. -/
    | elementRef
        {context evidence source environment before middle after base index
          requirements coercions element location position count}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (base_evaluates : ExpressionEvaluates program context evidence source
          environment before base (.arrayRef element location) middle)
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (counted : ViewLength after (.arrayRef element location) count)
        (within : position.val < count) :
        ExpressionFormEvaluates program context evidence source environment before
          (.elementRef base index) requirements coercions
          (.memref element location position.val) after
    /-- `CanStore.load(r)` reads the element a memref refers to, as std's
    `mload` through the memref does. -/
    | memrefLoad
        {context evidence source environment before after reference requirements
          coercions element location position value}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (reference_evaluates : ExpressionEvaluates program context evidence source
          environment before reference (.memref element location position) after)
        (reads : ViewReads after (.arrayRef element location) position value) :
        ExpressionFormEvaluates program context evidence source environment before
          (.memrefLoad reference) requirements coercions value after
    /-- `CanStore.store(r, v)` evaluates the memref, then the value, and the
    element the memref refers to takes the value, as std's `mstore` through the
    memref does. -/
    | memrefStore
        {context evidence source environment before middle after final reference value
          requirements coercions element location position stored cell elements updated}
        (layout : OrdinaryRequirementLayout requirements coercions [])
        (reference_evaluates : ExpressionEvaluates program context evidence source
          environment before reference (.memref element location position) middle)
        (value_evaluates : ExpressionEvaluates program context evidence source
          environment middle value stored after)
        (read : Heap.Reads after location cell)
        (current : cell.value = some (.arrayObject element elements))
        (replace : ValuesReplaceAt elements position stored updated)
        (write : Heap.Writes after location (some (.arrayObject element updated)) final) :
        ExpressionFormEvaluates program context evidence source environment before
          (.memrefStore reference value) requirements coercions .unit final
    /-- A trait's method called by its name evaluates its arguments left to
    right, as a direct call's are, then runs the implementation method its
    primary requirement selects on their values, as an operator's method is run
    (`BinaryOperationApplies.method`). The selection's trait name is left free:
    the primary requirement's goal names the trait, and under typing it is the
    call's own (`MethodSelected.trait_of_methodProfile`). The method's own type
    parameters are instantiated at the type arguments the call records. -/
    | methodCall
        {context evidence source environment before argumentsHeap after trait method
          typeArguments arguments requirements coercions owned argumentValues traitName
          bodyInstance calleeEvidence result}
        (layout : OrdinaryRequirementLayout requirements coercions owned)
        (arguments_evaluate : ExpressionsEvaluate program context evidence source
          environment before arguments argumentValues argumentsHeap)
        (selected : MethodSelected program context evidence traitName method
          typeArguments owned bodyInstance calleeEvidence)
        (invokes : BodyInvokes program bodyInstance calleeEvidence argumentsHeap
          argumentValues result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.methodCall trait method typeArguments arguments) requirements coercions result after
    /-- A literal that its type's `fromInteger` makes, at a builtin integer
    type: the builtin's, which constructs its value as `integerLiteral` does. -/
    | fromIntegerLiteralBuiltin
        {context evidence source environment heap literal resolution requirements
          coercions value}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (constructs : ResolvedIntegerLiteralConstructs context literal resolution
          value) :
        ExpressionFormEvaluates program context evidence source environment heap
          (.fromIntegerLiteral literal resolution) requirements coercions value heap
    /-- At a type that is no builtin integer type: the implementation of the
    builtin `Int` that its requirement selects runs its `fromInteger` on the
    literal's value as an `integer`, negative for a negative literal. -/
    | fromIntegerLiteralMethod
        {context evidence source environment before after literal resolution
          requirements coercions bodyInstance calleeEvidence result}
        {integer : Int}
        (layout : OrdinaryRequirementLayout requirements coercions
          [resolution.requirement])
        (meaning : SignedLiteralDenotes literal resolution.rawValue integer)
        (target : ¬ resolution.targetType.IntegerLiteralCarrier)
        (selected : FromIntegerMethodSelected program context evidence
          resolution.requirement resolution.targetType bodyInstance calleeEvidence)
        (invokes : BodyInvokes program bodyInstance calleeEvidence before
          [.integer integer] result after) :
        ExpressionFormEvaluates program context evidence source environment before
          (.fromIntegerLiteral literal resolution) requirements coercions result
          after

  /-- Left-to-right evaluation of an expression vector. -/
  inductive ExpressionsEvaluate (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List ExpressionId → List Value → Heap → Prop where
    | nil
        {context evidence source environment heap} :
        ExpressionsEvaluate program context evidence source environment heap [] []
          heap
    | cons
        {context evidence source environment before middle after expression
          expressions value values}
        (head : ExpressionEvaluates program context evidence source environment
          before expression value middle)
        (tail : ExpressionsEvaluate program context evidence source environment
          middle expressions values after) :
        ExpressionsEvaluate program context evidence source environment before
          (expression :: expressions) (value :: values) after

  /-- Place-index evaluation specialized to the mutually recursive source
  expression judgment. -/
  inductive SourceProjectionsEvaluate (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        List PlaceProjection → List EvaluatedProjection → Heap → Prop where
    | nil
        {context evidence source environment heap} :
        SourceProjectionsEvaluate program context evidence source environment heap
          [] [] heap
    | member
        {context evidence source environment before after name index projections
          evaluated}
        (tail : SourceProjectionsEvaluate program context evidence source environment
          before projections evaluated after) :
        SourceProjectionsEvaluate program context evidence source environment before
          (.member name index :: projections)
          (.member name index :: evaluated) after
    | index
        {context evidence source environment before middle after expression key
          projections evaluated}
        (head : ExpressionEvaluates program context evidence source environment
          before expression key middle)
        (tail : SourceProjectionsEvaluate program context evidence source environment
          middle projections evaluated after) :
        SourceProjectionsEvaluate program context evidence source environment before
          (.index expression :: projections) (.index key :: evaluated) after

  /-- Resolve one source place after evaluating every index exactly once. -/
  inductive SourcePlaceResolves (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment → Heap →
        PlaceResolution → ResolvedPlace → Heap → Prop where
    | intro
        {context evidence source environment before after place location initialCell
          currentCell evaluated initial selected}
        (root_lookup : Environment.LooksUp environment place.root location)
        (initial_read : Heap.Reads before location initialCell)
        (evaluate : SourceProjectionsEvaluate program context evidence source
          environment before place.projections evaluated after)
        (current_read : Heap.Reads after location currentCell)
        (initial_value : RootInitialValue currentCell initial)
        (selection : ProjectionsRead initial evaluated selected) :
        SourcePlaceResolves program context evidence source environment before place
          { location := location
            rootType := currentCell.type
            valueType := place.type
            projections := evaluated
            selected := selected }
          after
    /-- An element place `p[i]` on a memory array: its leading `p` resolves first,
    then the index, and the array's object, read after both, holds an element at
    the index, which is the snapshot. The resolved place is the object's own
    cell, so the write replaces the element there; an index from the length on
    faults with `Panic(0x32)` before the right side (`SourcePlaceFaults`). -/
    | element
        {context evidence source environment before middle after place leading index
          prefixTarget element location position cell elements selected}
        (projections_eq : place.projections = leading ++ [.element index])
        (prefix_resolves : SourcePlaceResolves program context evidence source
          environment before
          { place with projections := leading, type := TypeSystem.Ty.array place.type }
          prefixTarget middle)
        (prefix_selected : prefixTarget.selected = some (.arrayRef element location))
        (index_evaluates : ExpressionEvaluates program context evidence source
          environment middle index (.word position) after)
        (read : Heap.Reads after location cell)
        (initial_value : RootInitialValue cell (some (.arrayObject element elements)))
        (selection : ValueAt elements position.val selected) :
        SourcePlaceResolves program context evidence source environment before place
          { location := location
            rootType := cell.type
            valueType := place.type
            projections := [.element position.val]
            selected := some selected }
          after

  /-- Full target-before-RHS assignment transaction, specialized to source
  expression evaluation. -/
  inductive SourcePlaceAssignment (program : Program) :
      Context → EvidenceEnvironment → TypedSource →
        (Option Value → Value → Value → Prop) →
        Environment → Heap → PlaceResolution → ExpressionId →
        Value → Heap → Prop where
    | intro
        {context evidence source combine environment before targetHeap rhsHeap after
          place target rightExpression rightValue updatedRoot}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target targetHeap)
        (evaluate_right : ExpressionEvaluates program context evidence source
          environment targetHeap rightExpression rightValue rhsHeap)
        (write : ResolvedPlaceWrites
          (fun _ updated => combine target.selected rightValue updated)
          rhsHeap target updatedRoot after) :
        SourcePlaceAssignment program context evidence source combine environment
          before place rightExpression updatedRoot after

  /-- Snapshot-only place update used by unary assignment forms. -/
  inductive SourcePlaceSnapshotUpdate (program : Program) :
      Context → EvidenceEnvironment → TypedSource →
        (Option Value → Value → Prop) → Environment → Heap →
        PlaceResolution → Value → Heap → Prop where
    | intro
        {context evidence source modify environment before selectedHeap after place
          target updatedRoot}
        (resolve : SourcePlaceResolves program context evidence source environment
          before place target selectedHeap)
        (write : ResolvedPlaceWrites
          (fun _ updated => modify target.selected updated)
          selectedHeap target updatedRoot after) :
        SourcePlaceSnapshotUpdate program context evidence source modify environment
          before place updatedRoot after

  /-- Primitive or evidence-selected unary operation. The operand's static type
  (`operandType? source operand`) chooses a fixed-width integer type's meaning
  where it differs from Word's. -/
  inductive UnaryOperationApplies (program : Program) :
      Context → EvidenceEnvironment → Heap → Syntax.UnaryOp →
        Option TypeSystem.Ty → List RequirementId → Value → Value → Heap → Prop where
    | primitive
        {context evidence heap operator operandType input output}
        (applies : UnaryValueApplies operandType operator input output) :
        UnaryOperationApplies program context evidence heap operator operandType []
          input output heap
    | method
        {context evidence before after operator operandType input output requirements
          traitName methodName bodyInstance calleeEvidence}
        (dispatch : UnaryTraitDispatch operator traitName methodName)
        (selected : OperatorMethodSelected program context evidence traitName
          methodName requirements bodyInstance calleeEvidence)
        (invokes : BodyInvokes program bodyInstance calleeEvidence before [input]
          output after) :
        UnaryOperationApplies program context evidence before operator operandType
          requirements input output after

  /-- Primitive or evidence-selected strict binary operation. The operands'
  static type (`operandType? source left`) chooses a fixed-width integer type's
  meaning where it differs from Word's. -/
  inductive BinaryOperationApplies (program : Program) :
      Context → EvidenceEnvironment → Heap → Syntax.BinaryOp →
        Option TypeSystem.Ty → List RequirementId → Value → Value → Value → Heap →
        Prop where
    | primitive
        {context evidence heap operator operandType left right output}
        (applies : BinaryValueApplies operandType operator left right output) :
        BinaryOperationApplies program context evidence heap operator operandType []
          left right output heap
    | method
        {context evidence before after operator operandType left right output
          requirements traitName methodName bodyInstance calleeEvidence}
        (dispatch : BinaryTraitDispatch operator traitName methodName)
        (selected : OperatorMethodSelected program context evidence traitName
          methodName requirements bodyInstance calleeEvidence)
        (invokes : BodyInvokes program bodyInstance calleeEvidence before
          [left, right] output after) :
        BinaryOperationApplies program context evidence before operator operandType
          requirements left right output after

  /-- One evidence-checked coercion edge, either compiler-provided or backed by
  a selected source `coerce` method. -/
  inductive CoercionStepExecutes (program : Program) :
      Context → EvidenceEnvironment → Heap → CoercionStep →
        Value → Value → Heap → Prop where
    | primitive
        {context evidence heap step input output}
        (no_source_method : ∀ bodyInstance calleeEvidence,
          ¬ OperatorMethodSelected program context evidence "Coerce" "coerce"
            step.requirements bodyInstance calleeEvidence)
        (applies : CoercionApplies context step input output) :
        CoercionStepExecutes program context evidence heap step input output heap
    | method
        {context evidence before after step input output bodyInstance calleeEvidence}
        (selected : OperatorMethodSelected program context evidence "Coerce"
          "coerce" step.requirements bodyInstance calleeEvidence)
        (invokes : BodyInvokes program bodyInstance calleeEvidence before [input]
          output after) :
        CoercionStepExecutes program context evidence before step input output after

  /-- Left-to-right execution of a retained coercion path. -/
  inductive CoercionPathExecutes (program : Program) :
      Context → EvidenceEnvironment → Heap → List CoercionStep →
        Value → Value → Heap → Prop where
    | nil
        {context evidence heap value} :
        CoercionPathExecutes program context evidence heap [] value value heap
    | cons
        {context evidence before middle after step steps input converted output}
        (head : CoercionStepExecutes program context evidence before step input
          converted middle)
        (tail : CoercionPathExecutes program context evidence middle steps converted
          output after) :
        CoercionPathExecutes program context evidence before (step :: steps) input
          output after

  /-- Application of a first-class closure, global declaration, or builtin. -/
  inductive CallableApplies (program : Program) :
      Context → EvidenceEnvironment → EvidenceEnvironment → Heap →
        Value → List Value → Value → Heap → Prop where
    | builtin
        {context callerEvidence invocationEvidence heap function arguments result}
        (applies : BuiltinApplies function.id arguments result) :
        CallableApplies program context callerEvidence invocationEvidence heap
          (.builtin function) arguments result heap
    | global
        {context callerEvidence invocationEvidence before after function arguments
          result bodyInstance}
        (instantiates : FunctionInstantiates program function.instantiation
          bodyInstance)
        (invocation_eq : invocationEvidence = function.evidence)
        (covers : invocationEvidence.Covers bodyInstance.context)
        (invokes : BodyInvokes program bodyInstance invocationEvidence before
          arguments result after) :
        CallableApplies program context callerEvidence invocationEvidence before
          (.global function) arguments result after
    | closure
        {context callerEvidence invocationEvidence before copied bound after function
          arguments entry environment outcome result parameterTypes callContext
          finalContext}
        (invocation_eq : invocationEvidence = function.evidence)
        (frame : ClosureFrame program function)
        (parameters_extend : MonoBindersExtend function.source.owner
          function.context function.parameters parameterTypes callContext)
        (copy : EnvironmentCopies function.source function.captured before entry copied)
        (allocate : BindersAllocate entry copied function.parameters
          arguments environment bound)
        (execute : FunctionStatementsExecute program callContext function.evidence
          function.source environment bound function.body finalContext outcome after)
        (returned : outcome = .returned result) :
        CallableApplies program context callerEvidence invocationEvidence before
          (.closure function) arguments result after
    | closureUnit
        {context callerEvidence invocationEvidence before copied bound after function
          arguments entry environment outcome parameterTypes callContext finalContext}
        (invocation_eq : invocationEvidence = function.evidence)
        (frame : ClosureFrame program function)
        (result_unit : function.resultType = .unit)
        (parameters_extend : MonoBindersExtend function.source.owner
          function.context function.parameters parameterTypes callContext)
        (copy : EnvironmentCopies function.source function.captured before entry copied)
        (allocate : BindersAllocate entry copied function.parameters
          arguments environment bound)
        (execute : FunctionStatementsExecute program callContext function.evidence
          function.source environment bound function.body finalContext outcome after)
        (fell_through : ∃ finalEnvironment,
          outcome = .fallthrough finalEnvironment) :
        CallableApplies program context callerEvidence invocationEvidence before
          (.closure function) arguments .unit after

  /-- Invoke an instantiated catalog body from an empty lexical frame. -/
  inductive BodyInvokes (program : Program) :
      BodyInstance → EvidenceEnvironment → Heap → List Value →
        Value → Heap → Prop where
    | returned
        {bodyInstance evidence before bound after arguments environment roots result
          outcome inputTypes lexicalContext finalContext}
        (covers : evidence.Covers bodyInstance.context)
        (roots_eq : StatementRoots bodyInstance.source.roots roots)
        (inputs_extend : MonoBindersExtend bodyInstance.source.owner
          bodyInstance.context bodyInstance.source.inputs inputTypes lexicalContext)
        (allocate : BindersAllocate [] before bodyInstance.source.inputs arguments
          environment bound)
        (execute : FunctionStatementsExecute program lexicalContext evidence
          bodyInstance.source environment bound roots finalContext outcome after)
        (returned : outcome = .returned result) :
        BodyInvokes program bodyInstance evidence before arguments result after
    | unit
        {bodyInstance evidence before bound after arguments environment roots
          outcome inputTypes lexicalContext finalContext}
        (covers : evidence.Covers bodyInstance.context)
        (result_unit : bodyInstance.resultType = .unit)
        (roots_eq : StatementRoots bodyInstance.source.roots roots)
        (inputs_extend : MonoBindersExtend bodyInstance.source.owner
          bodyInstance.context bodyInstance.source.inputs inputTypes lexicalContext)
        (allocate : BindersAllocate [] before bodyInstance.source.inputs arguments
          environment bound)
        (execute : FunctionStatementsExecute program lexicalContext evidence
          bodyInstance.source environment bound roots finalContext outcome after)
        (fell_through : ∃ finalEnvironment,
          outcome = .fallthrough finalEnvironment) :
        BodyInvokes program bodyInstance evidence before arguments .unit after

  /-- Execute one statement occurrence.  Ordinary binders store an optional
  value at the monomorphic scheme body.  A canonical generalized direct-lambda
  initializer instead stores its principal closure descriptor without first
  evaluating the initializer at any one instantiation. -/
  inductive StatementExecutes (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → StatementId → Context → ControlOutcome → Heap → Prop where
    | letUninitialized
        {context finalContext evidence source environment before after id node binder
          location}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .letDecl binder none)
        (monomorphic : binder.scheme.quantified = [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.Allocates before binder.scheme.body none location after) :
        StatementExecutes program context evidence source environment before id
          finalContext (.fallthrough ((binder.id, location) :: environment)) after
    | letInitialized
        {context finalContext evidence source environment before middle after id node
          binder initializer value location}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .letDecl binder (some initializer))
        (evaluate : ExpressionEvaluates program context evidence source environment
          before initializer value middle)
        (monomorphic : binder.scheme.quantified = [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.Allocates middle binder.scheme.body (some value) location
          after) :
        StatementExecutes program context evidence source environment before id
          finalContext (.fallthrough ((binder.id, location) :: environment)) after
    | letInitializedGeneralized
        {context finalContext evidence source environment before middle after id node
          binder initializer captured function location}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .letDecl binder (some initializer))
        (snapshot : EnvironmentCopies source environment before captured middle)
        (captures : GeneralizedClosureCaptures context source captured binder
          initializer function)
        (polymorphic : binder.scheme.quantified ≠ [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.AllocatesGeneralized middle function location after) :
        StatementExecutes program context evidence source environment before id
          finalContext (.fallthrough ((binder.id, location) :: environment)) after
    | returnUnit
        {context evidence source environment heap id node}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .returnStmt none) :
        StatementExecutes program context evidence source environment heap id
          context (.returned .unit) heap
    | returnValue
        {context evidence source environment before after id node expression value}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .returnStmt (some expression))
        (evaluate : ExpressionEvaluates program context evidence source environment
          before expression value after) :
        StatementExecutes program context evidence source environment before id
          context (.returned value) after
    | expression
        {context evidence source environment before after id node expression
          semicolon value}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .expression expression semicolon)
        (evaluate : ExpressionEvaluates program context evidence source environment
          before expression value after) :
        StatementExecutes program context evidence source environment before id
          context (.fallthrough environment) after
    | assignValue
        {context evidence source environment before after id node assignment
          operator rhs updatedRoot}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .assignValue assignment operator rhs)
        (assignment_executes : SourcePlaceAssignment program context evidence source
          (CompoundAssignmentApplies assignment.target.type operator) environment before assignment.target rhs
          updatedRoot after) :
        StatementExecutes program context evidence source environment before id
          context (.fallthrough environment) after
    | assignBitNot
        {context evidence source environment before after id node assignment
          updatedRoot}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .assignBitNot assignment)
        (assignment_executes : SourcePlaceSnapshotUpdate program context evidence
          source (BitNotAssignmentApplies assignment.target.type) environment before
          assignment.target updatedRoot after) :
        StatementExecutes program context evidence source environment before id
          context (.fallthrough environment) after
    | ifTrue
        {context evidence source environment before middle after id node condition
          thenBody elseBody innerFinalContext outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody elseBody)
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) middle)
        (body_executes : StatementsExecute program context evidence source
          environment middle thenBody innerFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | ifFalseWithoutElse
        {context evidence source environment before after id node condition thenBody}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody none)
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) after) :
        StatementExecutes program context evidence source environment before id
          context (.fallthrough environment) after
    | ifFalseWithElse
        {context evidence source environment before middle after id node condition
          thenBody elseBody innerFinalContext outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .ifThen condition thenBody (some elseBody))
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) middle)
        (body_executes : StatementsExecute program context evidence source
          environment middle elseBody innerFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | block
        {context evidence source environment before after id node body
          innerFinalContext outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .block body)
        (body_executes : StatementsExecute program context evidence source
          environment before body innerFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | matchArm
        {context evidence source environment before scrutineeHeap hiddenHeap after
          id node resolution scrutinee scrutineeNode location armBody bindings
          binders values armContext armFinalContext armEnvironment bound outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (select : MatchCasesSelect context scrutinee resolution.cases
          resolution.defaultBody (.arm armBody bindings))
        (binders_eq : binders = bindings.map Prod.fst)
        (values_eq : values = bindings.map Prod.snd)
        (binders_extend : BindersExtend source.owner context binders armContext)
        (allocate_bindings : BindersAllocate environment hiddenHeap binders values
          armEnvironment bound)
        (execute : StatementsExecute program armContext evidence source armEnvironment
          bound armBody armFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | matchDefault
        {context evidence source environment before scrutineeHeap hiddenHeap after
          id node resolution scrutinee scrutineeNode location defaultBody
          defaultFinalContext outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (select : MatchCasesSelect context scrutinee resolution.cases
          resolution.defaultBody (.default defaultBody))
        (execute : StatementsExecute program context evidence source environment
          hiddenHeap defaultBody defaultFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | matchNoBranch
        {context evidence source environment before scrutineeHeap hiddenHeap id node
          resolution scrutinee scrutineeNode location}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .matchWith resolution)
        (scrutinee_contains : ContainsExpression source resolution.scrutinee
          scrutineeNode)
        (scrutinee_evaluates : ExpressionEvaluates program context evidence source
          environment before resolution.scrutinee scrutinee scrutineeHeap)
        (allocate_hidden : Heap.Allocates scrutineeHeap scrutineeNode.type
          (some scrutinee) location hiddenHeap)
        (select : MatchCasesSelect context scrutinee resolution.cases
          resolution.defaultBody .noBranch) :
        StatementExecutes program context evidence source environment before id
          context (.fallthrough environment) hiddenHeap
    | forLoop
        {context evidence source environment before initialized after id node
          initializer condition post body loopContext loopFinalContext loopEnvironment
          outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .forLoop initializer condition post body)
        (initializer_executes : ForItemsExecute program context evidence source
          environment before initializer loopContext loopEnvironment initialized)
        (iterate : ForLoopExecutes program loopContext evidence source loopEnvironment
          initialized condition post body loopFinalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | whileLoop
        {context evidence source environment before after id node condition body
          finalContext outcome}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .whileLoop condition body)
        (iterate : WhileExecutes program context evidence source environment before
          condition body finalContext outcome after) :
        StatementExecutes program context evidence source environment before id
          context (restoreControl environment outcome) after
    | breakStmt
        {context evidence source environment heap id node}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .breakStmt) :
        StatementExecutes program context evidence source environment heap id
          context (.breaking environment) heap
    | continueStmt
        {context evidence source environment heap id node}
        (contains : ContainsStatement source id node)
        (form_eq : node.form = .continueStmt) :
        StatementExecutes program context evidence source environment heap id
          context (.continuing environment) heap

  /-- Source-ordered statement execution with lexical-environment threading. -/
  inductive StatementsExecute (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List StatementId → Context → ControlOutcome → Heap → Prop where
    | nil
        {context evidence source environment heap} :
        StatementsExecute program context evidence source environment heap []
          context (.fallthrough environment) heap
    | cons
        {context middleContext finalContext evidence source environment before
          middle after statement statements nextEnvironment outcome}
        (head : StatementExecutes program context evidence source environment before
          statement middleContext (.fallthrough nextEnvironment) middle)
        (tail : StatementsExecute program middleContext evidence source
          nextEnvironment middle statements finalContext outcome after) :
        StatementsExecute program context evidence source environment before
          (statement :: statements) finalContext outcome after
    | terminal
        {context finalContext evidence source environment before after statement
          statements outcome}
        (head : StatementExecutes program context evidence source environment before
          statement finalContext outcome after)
        (terminal : TerminalControl outcome) :
        StatementsExecute program context evidence source environment before
          (statement :: statements) finalContext outcome after

  /-- Function-body sequencing adds the source language's final, semicolon-free
  implicit return convention. -/
  inductive FunctionStatementsExecute (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List StatementId → Context → ControlOutcome → Heap → Prop where
    | nil
        {context evidence source environment heap} :
        FunctionStatementsExecute program context evidence source environment heap
          [] context (.fallthrough environment) heap
    | tailExpression
        {context evidence source environment before after statement node expression
          value}
        (contains : ContainsStatement source statement node)
        (form_eq : node.form = .expression expression false)
        (evaluate : ExpressionEvaluates program context evidence source environment
          before expression value after) :
        FunctionStatementsExecute program context evidence source environment before
          [statement] context (.returned value) after
    | singleton
        {context finalContext evidence source environment before after statement node
          outcome}
        (contains : ContainsStatement source statement node)
        (not_tail : ∀ expression, node.form ≠ .expression expression false)
        (execute : StatementExecutes program context evidence source environment
          before statement finalContext outcome after) :
        FunctionStatementsExecute program context evidence source environment before
          [statement] finalContext outcome after
    | cons
        {context middleContext finalContext evidence source environment before middle
          after statement next rest nextEnvironment outcome}
        (head : StatementExecutes program context evidence source environment before
          statement middleContext (.fallthrough nextEnvironment) middle)
        (tail : FunctionStatementsExecute program middleContext evidence source
          nextEnvironment middle (next :: rest) finalContext outcome after) :
        FunctionStatementsExecute program context evidence source environment before
          (statement :: next :: rest) finalContext outcome after
    | terminal
        {context finalContext evidence source environment before after statement next
          rest outcome}
        (head : StatementExecutes program context evidence source environment before
          statement finalContext outcome after)
        (terminal : TerminalControl outcome) :
        FunctionStatementsExecute program context evidence source environment before
          (statement :: next :: rest) finalContext outcome after

  /-- Execute one canonical `for` header item, using the same ordinary-value or
  generalized-closure allocation boundary as statements. -/
  inductive ForItemExecutes (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ForItemForm → Context → Environment → Heap → Prop where
    | letUninitialized
        {context finalContext evidence source environment before after binder location}
        (monomorphic : binder.scheme.quantified = [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.Allocates before binder.scheme.body none location after) :
        ForItemExecutes program context evidence source environment before
          (.letDecl binder none) finalContext
          ((binder.id, location) :: environment) after
    | letInitialized
        {context finalContext evidence source environment before middle after binder
          initializer value location}
        (evaluate : ExpressionEvaluates program context evidence source environment
          before initializer value middle)
        (monomorphic : binder.scheme.quantified = [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.Allocates middle binder.scheme.body (some value) location
          after) :
        ForItemExecutes program context evidence source environment before
          (.letDecl binder (some initializer)) finalContext
          ((binder.id, location) :: environment) after
    | letInitializedGeneralized
        {context finalContext evidence source environment before middle after binder
          initializer captured function location}
        (snapshot : EnvironmentCopies source environment before captured middle)
        (captures : GeneralizedClosureCaptures context source captured binder
          initializer function)
        (polymorphic : binder.scheme.quantified ≠ [])
        (extension : BinderExtends source.owner context binder finalContext)
        (allocate : Heap.AllocatesGeneralized middle function location after) :
        ForItemExecutes program context evidence source environment before
          (.letDecl binder (some initializer)) finalContext
          ((binder.id, location) :: environment) after
    | expression
        {context evidence source environment before after expression value}
        (evaluate : ExpressionEvaluates program context evidence source environment
          before expression value after) :
        ForItemExecutes program context evidence source environment before
          (.expression expression) context environment after
    | assignValue
        {context evidence source environment before after assignment operator rhs
          updatedRoot}
        (execute : SourcePlaceAssignment program context evidence source
          (CompoundAssignmentApplies assignment.target.type operator) environment before assignment.target rhs
          updatedRoot after) :
        ForItemExecutes program context evidence source environment before
          (.assignValue assignment operator rhs) context environment after
    | assignBitNot
        {context evidence source environment before after assignment updatedRoot}
        (execute : SourcePlaceSnapshotUpdate program context evidence source
          (BitNotAssignmentApplies assignment.target.type) environment before
          assignment.target updatedRoot after) :
        ForItemExecutes program context evidence source environment before
          (.assignBitNot assignment) context environment after

  /-- Left-to-right execution of a `for` header vector. -/
  inductive ForItemsExecute (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → List ForItemForm → Context → Environment → Heap → Prop where
    | nil
        {context evidence source environment heap} :
        ForItemsExecute program context evidence source environment heap []
          context environment heap
    | cons
        {context middleContext finalContext evidence source environment before middle
          after item items nextEnvironment finalEnvironment}
        (head : ForItemExecutes program context evidence source environment before
          item middleContext nextEnvironment middle)
        (tail : ForItemsExecute program middleContext evidence source nextEnvironment
          middle items finalContext finalEnvironment after) :
        ForItemsExecute program context evidence source environment before
          (item :: items) finalContext finalEnvironment after

  /-- Fuel-free execution of a while loop. -/
  inductive WhileExecutes (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionId → List StatementId →
        Context → ControlOutcome → Heap → Prop where
    | done
        {context evidence source environment before after condition body}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) after) :
        WhileExecutes program context evidence source environment before condition
          body context (.fallthrough environment) after
    | nextFallthrough
        {context evidence source environment before conditionHeap bodyHeap after
          condition body bodyFinalContext bodyEnvironment outcome}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.fallthrough bodyEnvironment) bodyHeap)
        (next : WhileExecutes program context evidence source environment bodyHeap
          condition body context outcome after) :
        WhileExecutes program context evidence source environment before condition
          body context outcome after
    | nextContinue
        {context evidence source environment before conditionHeap bodyHeap after
          condition body bodyFinalContext bodyEnvironment outcome}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.continuing bodyEnvironment) bodyHeap)
        (next : WhileExecutes program context evidence source environment bodyHeap
          condition body context outcome after) :
        WhileExecutes program context evidence source environment before condition
          body context outcome after
    | breaks
        {context evidence source environment before conditionHeap after condition
          body bodyFinalContext bodyEnvironment}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.breaking bodyEnvironment) after) :
        WhileExecutes program context evidence source environment before condition
          body context (.fallthrough environment) after
    | returns
        {context evidence source environment before conditionHeap after condition
          body bodyFinalContext result}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.returned result) after) :
        WhileExecutes program context evidence source environment before condition
          body context (.returned result) after

  /-- Fuel-free execution of the iterative portion of a canonical for loop. -/
  inductive ForLoopExecutes (program : Program) :
      Context → EvidenceEnvironment → TypedSource → Environment →
        Heap → ExpressionId → List ForItemForm → List StatementId →
        Context → ControlOutcome → Heap → Prop where
    | done
        {context evidence source environment before after condition post body}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool false) after) :
        ForLoopExecutes program context evidence source environment before condition
          post body context (.fallthrough environment) after
    | nextFallthrough
        {context evidence source environment before conditionHeap bodyHeap postHeap
          after condition post body bodyFinalContext postFinalContext bodyEnvironment
          postEnvironment outcome}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.fallthrough bodyEnvironment) bodyHeap)
        (post_executes : ForItemsExecute program context evidence source environment
          bodyHeap post postFinalContext postEnvironment postHeap)
        (next : ForLoopExecutes program context evidence source environment postHeap
          condition post body context outcome after) :
        ForLoopExecutes program context evidence source environment before condition
          post body context outcome after
    | nextContinue
        {context evidence source environment before conditionHeap bodyHeap postHeap
          after condition post body bodyFinalContext postFinalContext bodyEnvironment
          postEnvironment outcome}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.continuing bodyEnvironment) bodyHeap)
        (post_executes : ForItemsExecute program context evidence source environment
          bodyHeap post postFinalContext postEnvironment postHeap)
        (next : ForLoopExecutes program context evidence source environment postHeap
          condition post body context outcome after) :
        ForLoopExecutes program context evidence source environment before condition
          post body context outcome after
    | breaks
        {context evidence source environment before conditionHeap after condition post
          body bodyFinalContext bodyEnvironment}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.breaking bodyEnvironment) after) :
        ForLoopExecutes program context evidence source environment before condition
          post body context (.fallthrough environment) after
    | returns
        {context evidence source environment before conditionHeap after condition post
          body bodyFinalContext result}
        (condition_evaluates : ExpressionEvaluates program context evidence source
          environment before condition (.bool true) conditionHeap)
        (body_executes : StatementsExecute program context evidence source environment
          conditionHeap body bodyFinalContext (.returned result) after) :
        ForLoopExecutes program context evidence source environment before condition
          post body context (.returned result) after

end

namespace StatementRoots

theorem length_eq {roots : List NodeId} {statements : List StatementId}
    (extracted : StatementRoots roots statements) :
    roots.length = statements.length := by
  induction extracted with
  | nil => rfl
  | cons _ induction => simp [induction]

end StatementRoots

namespace ExpressionEvaluates

/-- Every successful expression derivation is rooted in an actual occurrence
table member; no lookup function is trusted by the judgment. -/
theorem contains
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment}
    {before after : Heap} {id : ExpressionId} {value : Value}
    (evaluation : ExpressionEvaluates program context evidence source environment
      before id value after) :
    ∃ node, ContainsExpression source id node := by
  cases evaluation with
  | intro contains _ _ => exact ⟨_, contains⟩
  | generalizedLocal contains _ _ _ _ _ _ _ _ => exact ⟨_, contains⟩

end ExpressionEvaluates

namespace StatementExecutes

/-- Every successful statement derivation is likewise occurrence-backed. -/
theorem contains
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {source : TypedSource} {environment : Environment}
    {before after : Heap} {id : StatementId} {finalContext : Context}
    {outcome : ControlOutcome}
    (execution : StatementExecutes program context evidence source environment
      before id finalContext outcome after) :
    ∃ node, ContainsStatement source id node := by
  cases execution <;> first | exact ⟨_, by assumption⟩

end StatementExecutes

namespace CoercionPathExecutes

theorem empty
    {program : Program} {context : Context} {evidence : EvidenceEnvironment}
    {before after : Heap} {input output : Value}
    (execution : CoercionPathExecutes program context evidence before [] input
      output after) :
    output = input ∧ after = before := by
  cases execution
  exact ⟨rfl, rfl⟩

end CoercionPathExecutes

end Solcore.SourceSemantics.Dynamic
end

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.Initialization
/-! Successful declarative source execution never clears an initialized cell.
Allocations preserve existing cells; all source writes install a value. This
property needs no source typing or executable evaluator assumption. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.Dynamic
open Frontend Frontend.SourceInference TypeSystem

def HeapInitializationExtend (before after : Heap) : Prop :=
  ∀ location cell, Heap.Reads before location cell → cell.value ≠ none →
    ∃ current, Heap.Reads after location current ∧ current.value ≠ none

namespace HeapInitializationExtend

theorem refl (heap : Heap) : HeapInitializationExtend heap heap := by
  intro location cell read initialized
  exact ⟨cell, read, initialized⟩

theorem trans {first middle last : Heap}
    (left : HeapInitializationExtend first middle)
    (right : HeapInitializationExtend middle last) :
    HeapInitializationExtend first last := by
  intro location cell read initialized
  obtain ⟨current, read, initialized⟩ := left location cell read initialized
  exact right location current read initialized

theorem of_allocation {before after : Heap} {type : Ty} {value : Option Value}
    {location : Location} (allocation : Heap.Allocates before type value location after) :
    HeapInitializationExtend before after := by
  intro oldLocation cell read initialized
  exact ⟨cell, allocation.preserves_read read, initialized⟩

theorem of_generalized_allocation {before after : Heap} {function : GeneralizedClosure}
    {location : Location} (allocation : Heap.AllocatesGeneralized before function location after) :
    HeapInitializationExtend before after := by
  intro oldLocation cell read initialized
  exact ⟨cell, allocation.preserves_read read, initialized⟩

theorem of_write {before after : Heap} {written : Location} {value : Value}
    (write : Heap.Writes before written (some value) after) :
    HeapInitializationExtend before after := by
  intro location cell read initialized
  by_cases same : location = written
  · subst location
    obtain ⟨previous, _, updatedRead⟩ := write.reads_updated
    exact ⟨{previous with value := some value}, updatedRead, by simp⟩
  · exact ⟨cell, write.preserves_other same read, initialized⟩

end HeapInitializationExtend

theorem EnvironmentCopies.initialization_extends
    {source : TypedSource} {environment copies : Environment} {before after : Heap}
    (copy : EnvironmentCopies source environment before copies after) :
    HeapInitializationExtend before after := by
  intro location cell read initialized
  exact ⟨cell, copy.preserves_read read, initialized⟩

theorem NewArrayDefault.initialization_extends
    {before after : Heap} {element : Ty} {value : Value}
    (default : NewArrayDefault before element value after) :
    HeapInitializationExtend before after := by
  cases default with
  | word | fixed => exact .refl _
  | array allocates => exact .of_allocation allocates

theorem BindersAllocate.initialization_extends
    {environment finalEnvironment : Environment} {before after : Heap}
    {binders : List TypedBinder} {values : List Value}
    (trace : BindersAllocate environment before binders values finalEnvironment after) :
    HeapInitializationExtend before after := by
  induction trace with
  | nil => exact .refl _
  | cons allocation _ ih => exact (HeapInitializationExtend.of_allocation allocation).trans ih

theorem ResolvedPlaceWrites.initialization_extends
    {modify : Option Value → Value → Prop} {before after : Heap}
    {place : ResolvedPlace} {value : Value}
    (trace : ResolvedPlaceWrites modify before place value after) :
    HeapInitializationExtend before after := by
  cases trace with
  | intro _ _ _ _ write => exact .of_write write

set_option maxHeartbeats 1000000 in
mutual

  theorem ExpressionEvaluates.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {id : ExpressionId}
      {value : Value}
      {before after : Heap}
      (trace : ExpressionEvaluates program
        context evidence source environment before id value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .intro _ form coercions => (form.initialization_extends).trans coercions.initialization_extends
    | .generalizedLocal _ _ _ _ _ _ _ _ coercions => coercions.initialization_extends

  theorem ExpressionFormEvaluates.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {form : ExpressionForm}
      {requirements : List RequirementId}
      {coercions : List CoercionStep}
      {value : Value}
      {before after : Heap}
      (trace : ExpressionFormEvaluates program
        context evidence source environment before form requirements coercions value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .literal _ _ => .refl _
    | .integerLiteral _ _ => .refl _
    | .«local» _ _ _ _ _ => .refl _
    | .localEmptyMapping _ _ _ _ _ _ write => (HeapInitializationExtend.of_write write)
    | .declaration _ _ _ => .refl _
    | .builtinFunction _ => .refl _
    | .builtinBoolean _ => .refl _
    | .group _ inner_evaluates => inner_evaluates.initialization_extends
    | .tuple _ elements_evaluate _ => elements_evaluate.initialization_extends
    | .unary _ operand_evaluates applies =>
        (operand_evaluates.initialization_extends).trans applies.initialization_extends
    | .binaryShortCircuit _ left_evaluates _ _ => left_evaluates.initialization_extends
    | .binaryEvaluateRight _ left_evaluates _ right_evaluates applies =>
        ((left_evaluates.initialization_extends).trans right_evaluates.initialization_extends).trans applies.initialization_extends
    | .conditionalTrue _ condition_evaluates branch_evaluates =>
        (condition_evaluates.initialization_extends).trans branch_evaluates.initialization_extends
    | .conditionalFalse _ condition_evaluates branch_evaluates =>
        (condition_evaluates.initialization_extends).trans branch_evaluates.initialization_extends
    | .lambda _ snapshot => snapshot.initialization_extends
    | .directCall _ _ _ _ _ arguments_evaluate _ applies =>
        (arguments_evaluate.initialization_extends).trans applies.initialization_extends
    | .builtinCall _ arguments_evaluate applies =>
        (arguments_evaluate.initialization_extends).trans applies.initialization_extends
    | .indirectCall _ callee_evaluates arguments_evaluate _ argument_coercions _ _ _ applies =>
        (((callee_evaluates.initialization_extends).trans arguments_evaluate.initialization_extends).trans argument_coercions.initialization_extends).trans applies.initialization_extends
    | .constructor _ _ arguments_evaluate => arguments_evaluate.initialization_extends
    | .member _ base_evaluates _ => base_evaluates.initialization_extends
    | .proxy _ => .refl _
    | .indexFound _ base_evaluates index_evaluates _ =>
        (base_evaluates.initialization_extends).trans index_evaluates.initialization_extends
    | .indexDefault _ base_evaluates index_evaluates _ _ =>
        (base_evaluates.initialization_extends).trans index_evaluates.initialization_extends
    | .newArray _ length_evaluates _ default allocates =>
        ((length_evaluates.initialization_extends).trans default.initialization_extends).trans
          (HeapInitializationExtend.of_allocation allocates)
    | .arrayLength _ base_evaluates _ => base_evaluates.initialization_extends
    | .arrayIndex _ base_evaluates index_evaluates _ =>
        (base_evaluates.initialization_extends).trans index_evaluates.initialization_extends
    | .arrayLiteral _ elements_evaluate allocates =>
        (elements_evaluate.initialization_extends).trans
          (HeapInitializationExtend.of_allocation allocates)
    | .arraySlice _ base_evaluates bounds_evaluate _ _ _ _ =>
        (base_evaluates.initialization_extends).trans bounds_evaluate.initialization_extends
    | .toArray _ slice_evaluates _ allocates =>
        (slice_evaluates.initialization_extends).trans
          (HeapInitializationExtend.of_allocation allocates)
    | .elementRef _ base_evaluates index_evaluates _ _ =>
        (base_evaluates.initialization_extends).trans index_evaluates.initialization_extends
    | .memrefLoad _ reference_evaluates _ => reference_evaluates.initialization_extends
    | .memrefStore _ reference_evaluates value_evaluates _ _ _ write =>
        ((reference_evaluates.initialization_extends).trans
          value_evaluates.initialization_extends).trans
          (HeapInitializationExtend.of_write write)
    | .methodCall _ arguments_evaluate _ invokes =>
        (arguments_evaluate.initialization_extends).trans invokes.initialization_extends
    | .fromIntegerLiteralBuiltin _ _ => .refl _
    | .fromIntegerLiteralMethod _ _ _ _ invokes => invokes.initialization_extends

  theorem ExpressionsEvaluate.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List ExpressionId}
      {values : List Value}
      {before after : Heap}
      (trace : ExpressionsEvaluate program
        context evidence source environment before ids values after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .cons head tail => (head.initialization_extends).trans tail.initialization_extends

  theorem SourceProjectionsEvaluate.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {projections : List PlaceProjection}
      {evaluated : List EvaluatedProjection}
      {before after : Heap}
      (trace : SourceProjectionsEvaluate program
        context evidence source environment before projections evaluated after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .member tail => tail.initialization_extends
    | .index head tail => (head.initialization_extends).trans tail.initialization_extends

  theorem SourcePlaceResolves.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {place : PlaceResolution}
      {target : ResolvedPlace}
      {before after : Heap}
      (trace : SourcePlaceResolves program
        context evidence source environment before place target after) :
      HeapInitializationExtend before after :=
    match trace with
    | .intro _ _ evaluate _ _ _ => evaluate.initialization_extends
    | .element _ leadingResolves _ indexEvaluates _ _ _ =>
        leadingResolves.initialization_extends.trans indexEvaluates.initialization_extends

  theorem SourcePlaceAssignment.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {combine : Option Value → Value → Value → Prop}
      {place : PlaceResolution}
      {id : ExpressionId}
      {value : Value}
      {before after : Heap}
      (trace : SourcePlaceAssignment program
        context evidence source combine environment before place id value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .intro resolve evaluate_right write =>
        ((resolve.initialization_extends).trans evaluate_right.initialization_extends).trans write.initialization_extends

  theorem SourcePlaceSnapshotUpdate.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {modify : Option Value → Value → Prop}
      {place : PlaceResolution}
      {value : Value}
      {before after : Heap}
      (trace : SourcePlaceSnapshotUpdate program
        context evidence source modify environment before place value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .intro resolve write => (resolve.initialization_extends).trans write.initialization_extends

  theorem UnaryOperationApplies.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {operator : Syntax.UnaryOp} {operandType : Option TypeSystem.Ty}
      {requirements : List RequirementId}
      {input output : Value}
      {before after : Heap}
      (trace : UnaryOperationApplies program
        context evidence before operator operandType requirements input output after) :
      HeapInitializationExtend before after :=
    match trace with
    | .primitive _ => .refl _
    | .method _ _ invokes => invokes.initialization_extends

  theorem BinaryOperationApplies.initialization_extends {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {operator : Syntax.BinaryOp} {operandType : Option TypeSystem.Ty}
      {requirements : List RequirementId}
      {left right output : Value}
      {before after : Heap}
      (trace : BinaryOperationApplies program
        context evidence before operator operandType requirements left right output after) :
      HeapInitializationExtend before after :=
    match trace with
    | .primitive _ => .refl _
    | .method _ _ invokes => invokes.initialization_extends

  theorem CoercionStepExecutes.initialization_extends {program : Program}
      {context : Context} {evidence : EvidenceEnvironment} {step : CoercionStep} {input output : Value}
      {before after : Heap}
      (trace : CoercionStepExecutes program
        context evidence before step input output after) :
      HeapInitializationExtend before after :=
    match trace with
    | .primitive _ _ => .refl _
    | .method _ invokes => invokes.initialization_extends

  theorem CoercionPathExecutes.initialization_extends {program : Program}
      {context : Context} {evidence : EvidenceEnvironment} {steps : List CoercionStep} {input output : Value}
      {before after : Heap}
      (trace : CoercionPathExecutes program
        context evidence before steps input output after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .cons head tail => (head.initialization_extends).trans tail.initialization_extends

  theorem CallableApplies.initialization_extends {program : Program}
      {context : Context}
      {callerEvidence invocationEvidence : EvidenceEnvironment}
      {callable : Value}
      {arguments : List Value}
      {value : Value}
      {before after : Heap}
      (trace : CallableApplies program
        context callerEvidence invocationEvidence before callable arguments value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .builtin _ => .refl _
    | .global _ _ _ invokes => invokes.initialization_extends
    | .closure _ _ _ copy allocate execute _ =>
        ((copy.initialization_extends).trans allocate.initialization_extends).trans
          execute.initialization_extends
    | .closureUnit _ _ _ _ copy allocate execute _ =>
        ((copy.initialization_extends).trans allocate.initialization_extends).trans
          execute.initialization_extends

  theorem BodyInvokes.initialization_extends {program : Program}
      {bodyInstance : BodyInstance} {evidence : EvidenceEnvironment} {arguments : List Value} {value : Value}
      {before after : Heap}
      (trace : BodyInvokes program
        bodyInstance evidence before arguments value after) :
      HeapInitializationExtend before after :=
    match trace with
    | .returned _ _ _ allocate execute _ =>
        (allocate.initialization_extends).trans execute.initialization_extends
    | .unit _ _ _ _ allocate execute _ =>
        (allocate.initialization_extends).trans execute.initialization_extends

  theorem StatementExecutes.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {id : StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : StatementExecutes program
        context evidence source environment before id finalContext outcome after) :
      HeapInitializationExtend before after :=
    match trace with
    | .letUninitialized _ _ _ _ allocate => (HeapInitializationExtend.of_allocation allocate)
    | .letInitialized _ _ evaluate _ _ allocate =>
        (evaluate.initialization_extends).trans (HeapInitializationExtend.of_allocation allocate)
    | .letInitializedGeneralized _ _ snapshot _ _ _ allocate =>
        (snapshot.initialization_extends).trans
          (HeapInitializationExtend.of_generalized_allocation allocate)
    | .returnUnit _ _ => .refl _
    | .returnValue _ _ evaluate => evaluate.initialization_extends
    | .expression _ _ evaluate => evaluate.initialization_extends
    | .assignValue _ _ assignment_executes => assignment_executes.initialization_extends
    | .assignBitNot _ _ assignment_executes => assignment_executes.initialization_extends
    | .ifTrue _ _ condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends
    | .ifFalseWithoutElse _ _ condition_evaluates => condition_evaluates.initialization_extends
    | .ifFalseWithElse _ _ condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends
    | .block _ _ body_executes => body_executes.initialization_extends
    | .matchArm _ _ _ scrutinee_evaluates allocate_hidden _ _ _ _ allocate_bindings execute =>
        (((scrutinee_evaluates.initialization_extends).trans (HeapInitializationExtend.of_allocation allocate_hidden)).trans allocate_bindings.initialization_extends).trans execute.initialization_extends
    | .matchDefault _ _ _ scrutinee_evaluates allocate_hidden _ execute =>
        ((scrutinee_evaluates.initialization_extends).trans (HeapInitializationExtend.of_allocation allocate_hidden)).trans execute.initialization_extends
    | .matchNoBranch _ _ _ scrutinee_evaluates allocate_hidden _ =>
        (scrutinee_evaluates.initialization_extends).trans (HeapInitializationExtend.of_allocation allocate_hidden)
    | .forLoop _ _ initializer_executes iterate =>
        (initializer_executes.initialization_extends).trans iterate.initialization_extends
    | .whileLoop _ _ iterate => iterate.initialization_extends
    | .breakStmt _ _ => .refl _
    | .continueStmt _ _ => .refl _

  theorem StatementsExecute.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : StatementsExecute program
        context evidence source environment before ids finalContext outcome after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .cons head tail => (head.initialization_extends).trans tail.initialization_extends
    | .terminal head _ => head.initialization_extends

  theorem FunctionStatementsExecute.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : FunctionStatementsExecute program
        context evidence source environment before ids finalContext outcome after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .tailExpression _ _ evaluate => evaluate.initialization_extends
    | .singleton _ _ execute => execute.initialization_extends
    | .cons head tail => (head.initialization_extends).trans tail.initialization_extends
    | .terminal head _ => head.initialization_extends

  theorem ForItemExecutes.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment finalEnvironment : Environment}
      {item : ForItemForm}
      {before after : Heap}
      (trace : ForItemExecutes program
        context evidence source environment before item finalContext finalEnvironment after) :
      HeapInitializationExtend before after :=
    match trace with
    | .letUninitialized _ _ allocate => (HeapInitializationExtend.of_allocation allocate)
    | .letInitialized evaluate _ _ allocate =>
        (evaluate.initialization_extends).trans (HeapInitializationExtend.of_allocation allocate)
    | .letInitializedGeneralized snapshot _ _ _ allocate =>
        (snapshot.initialization_extends).trans
          (HeapInitializationExtend.of_generalized_allocation allocate)
    | .expression evaluate => evaluate.initialization_extends
    | .assignValue execute => execute.initialization_extends
    | .assignBitNot execute => execute.initialization_extends

  theorem ForItemsExecute.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment finalEnvironment : Environment}
      {items : List ForItemForm}
      {before after : Heap}
      (trace : ForItemsExecute program
        context evidence source environment before items finalContext finalEnvironment after) :
      HeapInitializationExtend before after :=
    match trace with
    | .nil => .refl _
    | .cons head tail => (head.initialization_extends).trans tail.initialization_extends

  theorem WhileExecutes.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {condition : ExpressionId}
      {body : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : WhileExecutes program
        context evidence source environment before condition body finalContext outcome after) :
      HeapInitializationExtend before after :=
    match trace with
    | .done condition_evaluates => condition_evaluates.initialization_extends
    | .nextFallthrough condition_evaluates body_executes next =>
        ((condition_evaluates.initialization_extends).trans body_executes.initialization_extends).trans next.initialization_extends
    | .nextContinue condition_evaluates body_executes next =>
        ((condition_evaluates.initialization_extends).trans body_executes.initialization_extends).trans next.initialization_extends
    | .breaks condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends
    | .returns condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends

  theorem ForLoopExecutes.initialization_extends {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {condition : ExpressionId}
      {post : List ForItemForm}
      {body : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : ForLoopExecutes program
        context evidence source environment before condition post body finalContext outcome after) :
      HeapInitializationExtend before after :=
    match trace with
    | .done condition_evaluates => condition_evaluates.initialization_extends
    | .nextFallthrough condition_evaluates body_executes post_executes next =>
        (((condition_evaluates.initialization_extends).trans body_executes.initialization_extends).trans post_executes.initialization_extends).trans next.initialization_extends
    | .nextContinue condition_evaluates body_executes post_executes next =>
        (((condition_evaluates.initialization_extends).trans body_executes.initialization_extends).trans post_executes.initialization_extends).trans next.initialization_extends
    | .breaks condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends
    | .returns condition_evaluates body_executes =>
        (condition_evaluates.initialization_extends).trans body_executes.initialization_extends

end

end Solcore.SourceSemantics.Dynamic
end

section
/-! ## The EVM state under the success judgments

No rule of the success judgments changes the EVM state a heap carries: every rule changes a
heap through allocation and writes alone. The statement is `after.evm = before.evm` on each
judgment, under the name `evm_eq`. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.Dynamic
open Frontend Frontend.SourceInference TypeSystem

theorem NewArrayDefault.evm_eq
    {before after : Heap} {element : Ty} {value : Value}
    (default : NewArrayDefault before element value after) :
    after.evm = before.evm := by
  cases default with
  | word | fixed => rfl
  | array allocates => exact allocates.evm_eq

theorem BindersAllocate.evm_eq
    {environment finalEnvironment : Environment} {before after : Heap}
    {binders : List TypedBinder} {values : List Value}
    (trace : BindersAllocate environment before binders values finalEnvironment after) :
    after.evm = before.evm := by
  induction trace with
  | nil => rfl
  | cons allocation _ ih => exact ih.trans allocation.evm_eq

theorem ResolvedPlaceWrites.evm_eq
    {modify : Option Value → Value → Prop} {before after : Heap}
    {place : ResolvedPlace} {value : Value}
    (trace : ResolvedPlaceWrites modify before place value after) :
    after.evm = before.evm := by
  cases trace with
  | intro _ _ _ _ write => exact write.evm_eq

set_option maxHeartbeats 1000000 in
mutual

  theorem ExpressionEvaluates.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {id : ExpressionId}
      {value : Value}
      {before after : Heap}
      (trace : ExpressionEvaluates program
        context evidence source environment before id value after) :
      after.evm = before.evm :=
    match trace with
    | .intro _ form coercions => coercions.evm_eq.trans form.evm_eq
    | .generalizedLocal _ _ _ _ _ _ _ _ coercions => coercions.evm_eq

  theorem ExpressionFormEvaluates.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {form : ExpressionForm}
      {requirements : List RequirementId}
      {coercions : List CoercionStep}
      {value : Value}
      {before after : Heap}
      (trace : ExpressionFormEvaluates program
        context evidence source environment before form requirements coercions value after) :
      after.evm = before.evm :=
    match trace with
    | .literal _ _ => rfl
    | .integerLiteral _ _ => rfl
    | .«local» _ _ _ _ _ => rfl
    | .localEmptyMapping _ _ _ _ _ _ write => write.evm_eq
    | .declaration _ _ _ => rfl
    | .builtinFunction _ => rfl
    | .builtinBoolean _ => rfl
    | .group _ inner_evaluates => inner_evaluates.evm_eq
    | .tuple _ elements_evaluate _ => elements_evaluate.evm_eq
    | .unary _ operand_evaluates applies => applies.evm_eq.trans operand_evaluates.evm_eq
    | .binaryShortCircuit _ left_evaluates _ _ => left_evaluates.evm_eq
    | .binaryEvaluateRight _ left_evaluates _ right_evaluates applies =>
        applies.evm_eq.trans (right_evaluates.evm_eq.trans left_evaluates.evm_eq)
    | .conditionalTrue _ condition_evaluates branch_evaluates =>
        branch_evaluates.evm_eq.trans condition_evaluates.evm_eq
    | .conditionalFalse _ condition_evaluates branch_evaluates =>
        branch_evaluates.evm_eq.trans condition_evaluates.evm_eq
    | .lambda _ snapshot => snapshot.evm_eq
    | .directCall _ _ _ _ _ arguments_evaluate _ applies =>
        applies.evm_eq.trans arguments_evaluate.evm_eq
    | .builtinCall _ arguments_evaluate applies => applies.evm_eq.trans arguments_evaluate.evm_eq
    | .indirectCall _ callee_evaluates arguments_evaluate _ argument_coercions _ _ _ applies =>
        applies.evm_eq.trans (argument_coercions.evm_eq.trans (arguments_evaluate.evm_eq.trans callee_evaluates.evm_eq))
    | .constructor _ _ arguments_evaluate => arguments_evaluate.evm_eq
    | .member _ base_evaluates _ => base_evaluates.evm_eq
    | .proxy _ => rfl
    | .indexFound _ base_evaluates index_evaluates _ =>
        index_evaluates.evm_eq.trans base_evaluates.evm_eq
    | .indexDefault _ base_evaluates index_evaluates _ _ =>
        index_evaluates.evm_eq.trans base_evaluates.evm_eq
    | .newArray _ length_evaluates _ default allocates =>
        allocates.evm_eq.trans (default.evm_eq.trans length_evaluates.evm_eq)
    | .arrayLength _ base_evaluates _ => base_evaluates.evm_eq
    | .arrayIndex _ base_evaluates index_evaluates _ =>
        index_evaluates.evm_eq.trans base_evaluates.evm_eq
    | .arrayLiteral _ elements_evaluate allocates => allocates.evm_eq.trans elements_evaluate.evm_eq
    | .arraySlice _ base_evaluates bounds_evaluate _ _ _ _ =>
        bounds_evaluate.evm_eq.trans base_evaluates.evm_eq
    | .toArray _ slice_evaluates _ allocates => allocates.evm_eq.trans slice_evaluates.evm_eq
    | .elementRef _ base_evaluates index_evaluates _ _ =>
        index_evaluates.evm_eq.trans base_evaluates.evm_eq
    | .memrefLoad _ reference_evaluates _ => reference_evaluates.evm_eq
    | .memrefStore _ reference_evaluates value_evaluates _ _ _ write =>
        write.evm_eq.trans (value_evaluates.evm_eq.trans reference_evaluates.evm_eq)
    | .methodCall _ arguments_evaluate _ invokes => invokes.evm_eq.trans arguments_evaluate.evm_eq
    | .fromIntegerLiteralBuiltin _ _ => rfl
    | .fromIntegerLiteralMethod _ _ _ _ invokes => invokes.evm_eq

  theorem ExpressionsEvaluate.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List ExpressionId}
      {values : List Value}
      {before after : Heap}
      (trace : ExpressionsEvaluate program
        context evidence source environment before ids values after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .cons head tail => tail.evm_eq.trans head.evm_eq

  theorem SourceProjectionsEvaluate.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {projections : List PlaceProjection}
      {evaluated : List EvaluatedProjection}
      {before after : Heap}
      (trace : SourceProjectionsEvaluate program
        context evidence source environment before projections evaluated after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .member tail => tail.evm_eq
    | .index head tail => tail.evm_eq.trans head.evm_eq

  theorem SourcePlaceResolves.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {place : PlaceResolution}
      {target : ResolvedPlace}
      {before after : Heap}
      (trace : SourcePlaceResolves program
        context evidence source environment before place target after) :
      after.evm = before.evm :=
    match trace with
    | .intro _ _ evaluate _ _ _ => evaluate.evm_eq
    | .element _ leadingResolves _ indexEvaluates _ _ _ =>
        indexEvaluates.evm_eq.trans leadingResolves.evm_eq

  theorem SourcePlaceAssignment.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {combine : Option Value → Value → Value → Prop}
      {place : PlaceResolution}
      {id : ExpressionId}
      {value : Value}
      {before after : Heap}
      (trace : SourcePlaceAssignment program
        context evidence source combine environment before place id value after) :
      after.evm = before.evm :=
    match trace with
    | .intro resolve evaluate_right write =>
        write.evm_eq.trans (evaluate_right.evm_eq.trans resolve.evm_eq)

  theorem SourcePlaceSnapshotUpdate.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {modify : Option Value → Value → Prop}
      {place : PlaceResolution}
      {value : Value}
      {before after : Heap}
      (trace : SourcePlaceSnapshotUpdate program
        context evidence source modify environment before place value after) :
      after.evm = before.evm :=
    match trace with
    | .intro resolve write => write.evm_eq.trans resolve.evm_eq

  theorem UnaryOperationApplies.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {operator : Syntax.UnaryOp} {operandType : Option TypeSystem.Ty}
      {requirements : List RequirementId}
      {input output : Value}
      {before after : Heap}
      (trace : UnaryOperationApplies program
        context evidence before operator operandType requirements input output after) :
      after.evm = before.evm :=
    match trace with
    | .primitive _ => rfl
    | .method _ _ invokes => invokes.evm_eq

  theorem BinaryOperationApplies.evm_eq {program : Program}
      {context : Context}
      {evidence : EvidenceEnvironment}
      {operator : Syntax.BinaryOp} {operandType : Option TypeSystem.Ty}
      {requirements : List RequirementId}
      {left right output : Value}
      {before after : Heap}
      (trace : BinaryOperationApplies program
        context evidence before operator operandType requirements left right output after) :
      after.evm = before.evm :=
    match trace with
    | .primitive _ => rfl
    | .method _ _ invokes => invokes.evm_eq

  theorem CoercionStepExecutes.evm_eq {program : Program}
      {context : Context} {evidence : EvidenceEnvironment} {step : CoercionStep} {input output : Value}
      {before after : Heap}
      (trace : CoercionStepExecutes program
        context evidence before step input output after) :
      after.evm = before.evm :=
    match trace with
    | .primitive _ _ => rfl
    | .method _ invokes => invokes.evm_eq

  theorem CoercionPathExecutes.evm_eq {program : Program}
      {context : Context} {evidence : EvidenceEnvironment} {steps : List CoercionStep} {input output : Value}
      {before after : Heap}
      (trace : CoercionPathExecutes program
        context evidence before steps input output after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .cons head tail => tail.evm_eq.trans head.evm_eq

  theorem CallableApplies.evm_eq {program : Program}
      {context : Context}
      {callerEvidence invocationEvidence : EvidenceEnvironment}
      {callable : Value}
      {arguments : List Value}
      {value : Value}
      {before after : Heap}
      (trace : CallableApplies program
        context callerEvidence invocationEvidence before callable arguments value after) :
      after.evm = before.evm :=
    match trace with
    | .builtin _ => rfl
    | .global _ _ _ invokes => invokes.evm_eq
    | .closure _ _ _ copy allocate execute _ =>
        execute.evm_eq.trans (allocate.evm_eq.trans copy.evm_eq)
    | .closureUnit _ _ _ _ copy allocate execute _ =>
        execute.evm_eq.trans (allocate.evm_eq.trans copy.evm_eq)

  theorem BodyInvokes.evm_eq {program : Program}
      {bodyInstance : BodyInstance} {evidence : EvidenceEnvironment} {arguments : List Value} {value : Value}
      {before after : Heap}
      (trace : BodyInvokes program
        bodyInstance evidence before arguments value after) :
      after.evm = before.evm :=
    match trace with
    | .returned _ _ _ allocate execute _ => execute.evm_eq.trans allocate.evm_eq
    | .unit _ _ _ _ allocate execute _ => execute.evm_eq.trans allocate.evm_eq

  theorem StatementExecutes.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {id : StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : StatementExecutes program
        context evidence source environment before id finalContext outcome after) :
      after.evm = before.evm :=
    match trace with
    | .letUninitialized _ _ _ _ allocate => allocate.evm_eq
    | .letInitialized _ _ evaluate _ _ allocate => allocate.evm_eq.trans evaluate.evm_eq
    | .letInitializedGeneralized _ _ snapshot _ _ _ allocate =>
        allocate.evm_eq.trans snapshot.evm_eq
    | .returnUnit _ _ => rfl
    | .returnValue _ _ evaluate => evaluate.evm_eq
    | .expression _ _ evaluate => evaluate.evm_eq
    | .assignValue _ _ assignment_executes => assignment_executes.evm_eq
    | .assignBitNot _ _ assignment_executes => assignment_executes.evm_eq
    | .ifTrue _ _ condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq
    | .ifFalseWithoutElse _ _ condition_evaluates => condition_evaluates.evm_eq
    | .ifFalseWithElse _ _ condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq
    | .block _ _ body_executes => body_executes.evm_eq
    | .matchArm _ _ _ scrutinee_evaluates allocate_hidden _ _ _ _ allocate_bindings execute =>
        execute.evm_eq.trans (allocate_bindings.evm_eq.trans (allocate_hidden.evm_eq.trans scrutinee_evaluates.evm_eq))
    | .matchDefault _ _ _ scrutinee_evaluates allocate_hidden _ execute =>
        execute.evm_eq.trans (allocate_hidden.evm_eq.trans scrutinee_evaluates.evm_eq)
    | .matchNoBranch _ _ _ scrutinee_evaluates allocate_hidden _ =>
        allocate_hidden.evm_eq.trans scrutinee_evaluates.evm_eq
    | .forLoop _ _ initializer_executes iterate => iterate.evm_eq.trans initializer_executes.evm_eq
    | .whileLoop _ _ iterate => iterate.evm_eq
    | .breakStmt _ _ => rfl
    | .continueStmt _ _ => rfl

  theorem StatementsExecute.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : StatementsExecute program
        context evidence source environment before ids finalContext outcome after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .cons head tail => tail.evm_eq.trans head.evm_eq
    | .terminal head _ => head.evm_eq

  theorem FunctionStatementsExecute.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {ids : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : FunctionStatementsExecute program
        context evidence source environment before ids finalContext outcome after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .tailExpression _ _ evaluate => evaluate.evm_eq
    | .singleton _ _ execute => execute.evm_eq
    | .cons head tail => tail.evm_eq.trans head.evm_eq
    | .terminal head _ => head.evm_eq

  theorem ForItemExecutes.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment finalEnvironment : Environment}
      {item : ForItemForm}
      {before after : Heap}
      (trace : ForItemExecutes program
        context evidence source environment before item finalContext finalEnvironment after) :
      after.evm = before.evm :=
    match trace with
    | .letUninitialized _ _ allocate => allocate.evm_eq
    | .letInitialized evaluate _ _ allocate => allocate.evm_eq.trans evaluate.evm_eq
    | .letInitializedGeneralized snapshot _ _ _ allocate => allocate.evm_eq.trans snapshot.evm_eq
    | .expression evaluate => evaluate.evm_eq
    | .assignValue execute => execute.evm_eq
    | .assignBitNot execute => execute.evm_eq

  theorem ForItemsExecute.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment finalEnvironment : Environment}
      {items : List ForItemForm}
      {before after : Heap}
      (trace : ForItemsExecute program
        context evidence source environment before items finalContext finalEnvironment after) :
      after.evm = before.evm :=
    match trace with
    | .nil => rfl
    | .cons head tail => tail.evm_eq.trans head.evm_eq

  theorem WhileExecutes.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {condition : ExpressionId}
      {body : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : WhileExecutes program
        context evidence source environment before condition body finalContext outcome after) :
      after.evm = before.evm :=
    match trace with
    | .done condition_evaluates => condition_evaluates.evm_eq
    | .nextFallthrough condition_evaluates body_executes next =>
        next.evm_eq.trans (body_executes.evm_eq.trans condition_evaluates.evm_eq)
    | .nextContinue condition_evaluates body_executes next =>
        next.evm_eq.trans (body_executes.evm_eq.trans condition_evaluates.evm_eq)
    | .breaks condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq
    | .returns condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq

  theorem ForLoopExecutes.evm_eq {program : Program}
      {context finalContext : Context}
      {evidence : EvidenceEnvironment}
      {source : TypedSource}
      {environment : Environment}
      {condition : ExpressionId}
      {post : List ForItemForm}
      {body : List StatementId}
      {outcome : ControlOutcome}
      {before after : Heap}
      (trace : ForLoopExecutes program
        context evidence source environment before condition post body finalContext outcome after) :
      after.evm = before.evm :=
    match trace with
    | .done condition_evaluates => condition_evaluates.evm_eq
    | .nextFallthrough condition_evaluates body_executes post_executes next =>
        next.evm_eq.trans (post_executes.evm_eq.trans (body_executes.evm_eq.trans condition_evaluates.evm_eq))
    | .nextContinue condition_evaluates body_executes post_executes next =>
        next.evm_eq.trans (post_executes.evm_eq.trans (body_executes.evm_eq.trans condition_evaluates.evm_eq))
    | .breaks condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq
    | .returns condition_evaluates body_executes =>
        body_executes.evm_eq.trans condition_evaluates.evm_eq


end

end Solcore.SourceSemantics.Dynamic
end
