import Solcore.Core.Primitive
import Solcore.Frontend.SourceInference.TypedIR
import Solcore.SourceSemantics.Context
import Solcore.SourceSemantics.Traits

/-!
# Values and runtime types

The mathematical values of the source language. Main declarations: `Dynamic.Value`,
`Dynamic.Closure`, `Dynamic.GeneralizedClosure`, `Dynamic.SemanticFault`,
`Dynamic.ExpressionOutcome`, `Dynamic.ControlOutcome`, `Dynamic.ValueRuntimeType`.
-/

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.Value
/-!
Proof-facing values for the declarative source dynamics.

These carriers are independent of the executable source runtime.  In
particular, a closure retains the typed occurrence graph and an environment of
abstract locations, while a global function retains its exact generic
instantiation.  No evaluator result is embedded in these definitions.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open Frontend
open Frontend.SourceInference
open TypeSystem

/-- Concrete dictionaries captured by first-class functions. -/
abbrev EvidenceEnvironment := List (ProgramPredicate × TraitEvidence)

/-- An abstract address in the source-level heap. -/
structure Location where
  index : Nat
  deriving Repr, BEq, DecidableEq

/-- Lexical bindings point to cells.  A closure's captured environment points
to its own snapshot cells, which only closure applications copy. -/
abbrev Environment := List (Resolved.LocalId × Location)

/-- A source closure contains code and the locations of its snapshot cells,
but no recursive value payload.  This separation keeps the value carrier
strictly positive. -/
structure Closure where
  parameters : List TypedBinder
  resultType : Ty
  body : List StatementId
  source : TypedSource
  captured : Environment
  context : Context
  evidence : EvidenceEnvironment
  deriving Repr

/-- Principal code stored for a generalized direct-lambda local.  Evidence is
supplied at each use site because distinct instantiations can require distinct
dictionaries.  The initializer identity keeps the carrier tied to the exact
source occurrence from which the direct-lambda components were recovered. -/
structure GeneralizedClosure where
  binder : TypedBinder
  initializer : ExpressionId
  parameters : List TypedBinder
  resultType : Ty
  body : List StatementId
  source : TypedSource
  captured : Environment
  definitionContext : Context
  deriving Repr

/-- A first-class top-level function at one exact generic instantiation. -/
structure GlobalFunction where
  instantiation : DeclarationInstantiation
  evidence : EvidenceEnvironment
  deriving Repr

/-- A first-class compiler-provided source function. -/
structure BuiltinFunction where
  id : BuiltinFunctionId
  deriving Repr, BEq, DecidableEq

/-- Mathematical source values.  Constructor values retain their nominal
instantiation, and mappings retain mathematical key/value entries rather than
borrowing any representation from the executable runtime. -/
inductive Value where
  | unit
  | bool (value : Bool)
  | word (value : Core.Word)
  | integer (value : Int)
  | string (bytes : Evm.Bytes)
  | product (left right : Value)
  | proxy (inner : Ty)
  | constructed
      (instantiation : DataConstructorInstantiation)
      (arguments : List Value)
  | mapping
      (keyType valueType : Ty)
      (entries : List (Value × Value))
  | closure (function : Closure)
  | global (function : GlobalFunction)
  | builtin (function : BuiltinFunction)
  /-- A memory array of `element`: the location of the heap cell that holds
  its elements, as Core's `cellRef` names a cell. -/
  | arrayRef (element : Ty) (location : Location)
  /-- The elements of a memory array of `element`, which only the array's heap
  cell holds. -/
  | arrayObject (element : Ty) (elements : List Value)
  /-- A slice: `length` elements of `base`, a memory array or a slice, from its
  element `start` on, as std's `arraySlice(coll, start, length)`. -/
  | arraySlice (base : Value) (start length : Nat)
  /-- A memref: element `position` of the memory array of `element` whose heap
  cell is at `location`, as std's `memref(p + 32 + 32·i)`. -/
  | memref (element : Ty) (location : Location) (position : Nat)
  deriving Repr

/-- Semantic failures are observable stuck outcomes of source evaluation.
They describe the source-level reason and do not mention an implementation's
fuel counter, call-edge cache, or specialization worklist. -/
inductive SemanticFault where
  | missingExpression (id : ExpressionId)
  | missingStatement (id : StatementId)
  | unboundLocal (id : Resolved.LocalId)
  | danglingLocation (location : Location)
  | uninitializedLocation (location : Location)
  | unsupportedPolymorphicBinder (id : Resolved.LocalId)
  | missingDeclaration (id : Resolved.DeclarationId)
  | typeMismatch (expected actual : Ty)
  /-- The requested mapping entry is absent and its value type has no
  canonical default. The typed-source runtime observes this reason as
  `RuntimeError.typeMismatch valueType none`. -/
  | missingMappingDefault (valueType : Ty)
  | notCallable
  | argumentArityMismatch (expected actual : Nat)
  | invalidUnaryOperand (operator : Syntax.UnaryOp)
  | invalidBinaryOperands (operator : Syntax.BinaryOp)
  | invalidAssignmentOperands (operator : Syntax.ValueAssignOp)
  | invalidProjection
  | invalidPattern
  | unsatisfiedRequirement (id : RequirementId)
  | stagingViolation
  | controlEscapedFunction
  /-- Solidity's `Panic(code)`, such as `0x12` for unchecked division by
  zero. The Rust compiler emits a revert carrying the panic code. -/
  | panic (code : UInt8)
  /-- A conversion of a word that is not canonical for its fixed-width type,
  such as `uint8(256)`: std's ABI decoders revert with
  `DirtyHigherBitsForInteger()`, `Error(0x6cc54a63)`, on such a word. -/
  | dirtyHigherBitsForInteger
  /-- An EVM halt from assembly or a string memory operation. The fault heap carries the
  state at the halting opcode. The caller handles rollback of a reverted frame's writes. -/
  | halted (halt : Solcore.Evm.Halt)
  deriving Repr, DecidableEq

/-- Terminal result of one expression evaluation.  Heap evolution is kept as
a parameter of the future evaluation judgment, not hidden in this outcome. -/
inductive ExpressionOutcome where
  | value (result : Value)
  | fault (reason : SemanticFault)
  deriving Repr

/-- Statement-level control transfer.  Continuing execution retains the
current lexical environment; return discards it at the function boundary. -/
inductive ControlOutcome where
  | fallthrough (environment : Environment)
  | returned (value : Value)
  | breaking (environment : Environment)
  | continuing (environment : Environment)
  | fault (reason : SemanticFault)
  deriving Repr

namespace ControlOutcome

/-- Exactly the ordinary and loop-local transfers retain an environment. -/
def environment? : ControlOutcome → Option Environment
  | .fallthrough environment
  | .breaking environment
  | .continuing environment => some environment
  | .returned _
  | .fault _ => none

@[simp] theorem environment?_fallthrough (environment : Environment) :
    (ControlOutcome.fallthrough environment).environment? = some environment :=
  rfl

@[simp] theorem environment?_returned (value : Value) :
    (ControlOutcome.returned value).environment? = none :=
  rfl

@[simp] theorem environment?_breaking (environment : Environment) :
    (ControlOutcome.breaking environment).environment? = some environment :=
  rfl

@[simp] theorem environment?_continuing (environment : Environment) :
    (ControlOutcome.continuing environment).environment? = some environment :=
  rfl

@[simp] theorem environment?_fault (reason : SemanticFault) :
    (ControlOutcome.fault reason).environment? = none :=
  rfl

end ControlOutcome

end Solcore.SourceSemantics.Dynamic

/-! A literal's constant (`ConstantValue`) as the value it stands for. -/

namespace Solcore.Frontend.SourceInference

open Solcore.SourceSemantics.Dynamic

mutual
  /-- The value a constant stands for. -/
  def ConstantValue.toValue : ConstantValue → Value
    | .unit => .unit
    | .bool value => .bool value
    | .word value => .word value
    | .integer value => .integer value
    | .product left right => .product left.toValue right.toValue
    | .constructed instantiation arguments => .constructed instantiation arguments.toValues

  /-- The values constant arguments stand for. -/
  def ConstantValues.toValues : ConstantValues → List Value
    | .nil => []
    | .cons head tail => head.toValue :: tail.toValues
end

end Solcore.Frontend.SourceInference

/-! The constant a value is, the converse of `ConstantValue.toValue`. -/

namespace Solcore.SourceSemantics.Dynamic

open Frontend.SourceInference

mutual
  /-- The constant a value is: no closure, no location, no string, no mapping. -/
  def valueConstant? : Value → Option ConstantValue
    | .unit => some .unit
    | .bool value => some (.bool value)
    | .word value => some (.word value)
    | .integer value => some (.integer value)
    | .product left right =>
        match valueConstant? left, valueConstant? right with
        | some left, some right => some (.product left right)
        | _, _ => none
    | .constructed instantiation arguments =>
        match valuesConstant? arguments with
        | some arguments => some (.constructed instantiation arguments)
        | none => none
    | _ => none

  def valuesConstant? : List Value → Option ConstantValues
    | [] => some .nil
    | value :: values =>
        match valueConstant? value, valuesConstant? values with
        | some head, some tail => some (.cons head tail)
        | _, _ => none
end

mutual
  theorem valueConstant?_sound : (value : Value) → (constant : ConstantValue) →
      valueConstant? value = some constant → constant.toValue = value
    | .unit, _, found | .bool _, _, found | .word _, _, found | .integer _, _, found => by
        simp only [valueConstant?, Option.some.injEq] at found
        subst found; rfl
    | .product left right, constant, found => by
        simp only [valueConstant?] at found
        cases leftFound : valueConstant? left <;> cases rightFound : valueConstant? right <;>
          simp only [leftFound, rightFound, reduceCtorEq, Option.some.injEq] at found
        subst found
        simp [ConstantValue.toValue, valueConstant?_sound left _ leftFound,
          valueConstant?_sound right _ rightFound]
    | .constructed instantiation arguments, constant, found => by
        simp only [valueConstant?] at found
        cases argumentsFound : valuesConstant? arguments <;>
          simp only [argumentsFound, reduceCtorEq, Option.some.injEq] at found
        subst found
        simp [ConstantValue.toValue, valuesConstant?_sound arguments _ argumentsFound]
    | .string _, _, found | .proxy _, _, found | .mapping _ _ _, _, found | .closure _, _, found
    | .global _, _, found | .builtin _, _, found | .arrayRef _ _, _, found
    | .arrayObject _ _, _, found | .arraySlice _ _ _, _, found | .memref _ _ _, _, found => by
        simp [valueConstant?] at found

  theorem valuesConstant?_sound : (values : List Value) → (constants : ConstantValues) →
      valuesConstant? values = some constants → constants.toValues = values
    | [], _, found => by
        simp only [valuesConstant?, Option.some.injEq] at found
        subst found; rfl
    | value :: values, constants, found => by
        simp only [valuesConstant?] at found
        cases headFound : valueConstant? value <;> cases tailFound : valuesConstant? values <;>
          simp only [headFound, tailFound, reduceCtorEq, Option.some.injEq] at found
        subst found
        simp [ConstantValues.toValues, valueConstant?_sound value _ headFound,
          valuesConstant?_sound values _ tailFound]
end

end Solcore.SourceSemantics.Dynamic
end

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.RuntimeType
/-! Source runtime type compatibility erases staging and fixed-width integer
types recursively. Canonical
shallow metadata remains raw; a runtime key guard compares its normalized
view with the normalized expected type. Defaults and diagnostics retain the
original expected metadata. No runtime value codec or evaluator is imported. -/
set_option autoImplicit false
namespace Solcore.SourceSemantics.Dynamic
open Frontend Frontend.SourceInference TypeSystem

/-- Erase availability annotations throughout a source type, and give the
twelve fixed-width integer types the runtime type `word`: their values are
canonical words. The lowering's metadata view (`SourceCoreRawMetadata.runtimeType`)
keeps them, so word operations never apply to them. -/
@[simp] def runtimeType : Ty → Ty
  | .variable id => .variable id
  | .parameter id => .parameter id
  | .constructor (.builtin (.fixed _)) => .word
  | .constructor id => .constructor id
  | .application function argument => .application (runtimeType function) (runtimeType argument)
  | .function parameter result => .function (runtimeType parameter) (runtimeType result)
  | .product left right => .product (runtimeType left) (runtimeType right)
  | .mapping key value => .mapping (runtimeType key) (runtimeType value)
  | .proxy inner => .proxy (runtimeType inner)
  | .comptime inner => runtimeType inner
  | .error => .error

@[simp] theorem runtimeType_idempotent (type : Ty) : runtimeType (runtimeType type) = runtimeType type := by
  induction type
  case constructor id =>
    cases id with
    | builtin builtin => cases builtin <;> rfl
    | declaration _ => rfl
  all_goals simp_all [runtimeType]

/-- Canonical shallow runtime type of every mathematical source value. -/
inductive ValueRuntimeType : Value → Ty → Prop where
  | unit : ValueRuntimeType .unit .unit
  | bool (value : Bool) : ValueRuntimeType (.bool value) .bool
  | word (value : Core.Word) : ValueRuntimeType (.word value) .word
  | integer (value : Int) : ValueRuntimeType (.integer value) .integer
  | string (bytes : Evm.Bytes) : ValueRuntimeType (.string bytes) .string
  | product
      {left right : Value} {leftType rightType : Ty}
      (left_type : ValueRuntimeType left leftType)
      (right_type : ValueRuntimeType right rightType) :
      ValueRuntimeType (.product left right) (.product leftType rightType)
  | proxy (inner : Ty) : ValueRuntimeType (.proxy inner) (.proxy inner)
  | constructed
      (instantiation : DataConstructorInstantiation) (arguments : List Value) :
      ValueRuntimeType (.constructed instantiation arguments)
        instantiation.resultType
  | mapping (keyType valueType : Ty) (entries : List (Value × Value)) :
      ValueRuntimeType (.mapping keyType valueType entries)
        (.mapping keyType valueType)
  | closure (function : Closure) :
      ValueRuntimeType (.closure function)
        (.function
          (Ty.productMany (function.parameters.map fun binder => binder.scheme.body))
          function.resultType)
  | global (function : GlobalFunction) :
      ValueRuntimeType (.global function) function.instantiation.type
  | builtin (function : BuiltinFunction) :
      ValueRuntimeType (.builtin function) function.id.type
  | arrayRef (element : Ty) (location : Location) :
      ValueRuntimeType (.arrayRef element location) (.array element)
  | arrayObject (element : Ty) (elements : List Value) :
      ValueRuntimeType (.arrayObject element elements) (.arrayObject element)
  | arraySlice
      {base : Value} {baseType : Ty} (start length : Nat)
      (base_type : ValueRuntimeType base baseType) :
      ValueRuntimeType (.arraySlice base start length) (.arraySlice baseType)
  | memref (element : Ty) (location : Location) (position : Nat) :
      ValueRuntimeType (.memref element location position) (.memref element)

/-- The retained shallow metadata of a mathematical value is unique. -/
theorem ValueRuntimeType.functional {value : Value} {first second : Ty}
    (typed : ValueRuntimeType value first) (other : ValueRuntimeType value second) : first = second := by
  induction typed generalizing second with
  | unit | bool | word | integer | string | proxy | constructed | mapping | closure | global | builtin
  | arrayRef | arrayObject | memref => cases other; rfl
  | product left right first second =>
    cases other with
    | product a b => simp only [first a, second b]
  | arraySlice start length base ih =>
    cases other with
    | arraySlice _ _ other => rw [ih other]

/-- A key passes its runtime type guard when its canonical shallow type
and the retained expected type have the same runtime shape. -/
inductive ValueRuntimeTypeMatches (value : Value) (expected : Ty) : Prop where
  | intro {actual : Ty} (typed : ValueRuntimeType value actual)
      (same : runtimeType actual = runtimeType expected) : ValueRuntimeTypeMatches value expected

/-- Existing exact type receipts imply the runtime guard. -/
theorem ValueRuntimeType.matches {value : Value} {type : Ty} (typed : ValueRuntimeType value type) :
    ValueRuntimeTypeMatches value type := .intro typed rfl

namespace ValueRuntimeTypeMatches

theorem of_view {value : Value} {actual expected : Ty}
    (typed : ValueRuntimeType value actual) (same : runtimeType actual = runtimeType expected) :
    ValueRuntimeTypeMatches value expected := .intro typed same

theorem agrees {value : Value} {actual expected : Ty}
    (accepted : ValueRuntimeTypeMatches value expected) (typed : ValueRuntimeType value actual) :
    runtimeType actual = runtimeType expected := by
  cases accepted with
  | intro canonical same => exact (congrArg runtimeType (typed.functional canonical)).trans same

theorem bool (value : Bool) : ValueRuntimeTypeMatches (.bool value) .bool := (ValueRuntimeType.bool value).matches
theorem word (value : Core.Word) : ValueRuntimeTypeMatches (.word value) .word := (ValueRuntimeType.word value).matches
theorem integer (value : Int) : ValueRuntimeTypeMatches (.integer value) .integer := (ValueRuntimeType.integer value).matches

end ValueRuntimeTypeMatches
end Solcore.SourceSemantics.Dynamic
end
