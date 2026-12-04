import Solcore.SourceSemantics.Graph
import Solcore.SourceSemantics.Instantiation
import Solcore.SourceSemantics.Static
import Solcore.SourceSemantics.Dynamic.Evidence
import Solcore.SourceSemantics.Dynamic.Heap

/-!
# Runtime typing

Typing of values, closures, cells and heaps, and default values. Main declarations:
`Dynamic.ValueHasType`, `Dynamic.HeapWellTyped`, `Dynamic.EnvironmentAgrees`,
`Dynamic.ClosureCodeValid`, `Dynamic.DefaultValue`.
-/

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.Typing
/-!
Deep, declarative typing for source-level values and heaps.

Unlike the executable runtime's shallow type projection, these judgments
validate nominal constructor provenance, every mapping entry, closure code and
captures, and exact top-level declaration instantiations.  Heap dependence is
limited to the declared types of captured cells.  This makes the invariant
stable under allocation and type-preserving writes, including cyclic heaps of
closures.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open Frontend
open Frontend.SourceInference
open TypeSystem

/-- A closure points at an actual lambda occurrence whose form-level typing
checks monomorphic parameters, the complete statement body, and ordinary
completion at the retained result type.  The enclosing expression judgment
separately validates occurrence membership, retained types, and requirements. -/
structure ClosureCodeValid (context : Context) (function : Closure) : Prop where
  owner : context.currentDeclaration = some function.source.owner
  closed : function.context.typeParameters = []
  variables_closed : function.context.typeVariables = []
  residual_variables_open : function.context.residualTypeVariables = true
  graph : OccurrenceGraphWellFormed function.source
  requirement_ledger : RuntimeRequirementLedgerValid context
  occurrence :
    ∃ id node,
      ContainsExpression function.source id node ∧
      node.form = .lambda function.parameters function.resultType function.body ∧
      node.rawType = .function
        (Ty.productMany (function.parameters.map (fun binder => binder.scheme.body)))
        function.resultType ∧
      ExpressionFormHasRawType function.source context node.form
        (.function
          (Ty.productMany
            (function.parameters.map (fun binder => binder.scheme.body)))
          function.resultType) (.ordinary [])

/-- Principal code for a generalized direct-lambda local is tied to the exact
initializer occurrence and to the context in which its scheme was formed.
The empty retained requirement and coercion lists are intentional: runtime
materialization produces the lambda closure directly rather than replaying
initializer-level evidence or coercion evaluation. -/
structure GeneralizedClosureCodeValid
    (function : GeneralizedClosure) : Prop where
  owner : function.definitionContext.currentDeclaration =
    some function.source.owner
  closed : function.definitionContext.typeParameters = []
  variables_closed : function.definitionContext.typeVariables = []
  residual_variables_open :
    function.definitionContext.residualTypeVariables = true
  polymorphic : function.binder.scheme.quantified ≠ []
  binder_well_formed : BinderWellFormed function.definitionContext
    function.source.owner function.binder
  requirements_well_formed : LocalSchemeRequirementsWellFormed
    function.definitionContext function.binder
  generalizes : SchemeGeneralizesExcept function.definitionContext
    (localSchemeTemplateIds function.binder) function.binder.scheme
  graph : OccurrenceGraphWellFormed function.source
  requirement_ledger : RuntimeRequirementLedgerValid function.definitionContext
  occurrence :
    ∃ node,
      ContainsExpression function.source function.initializer node ∧
      node.form = .lambda function.parameters function.resultType
        function.body ∧
      node.rawType = function.binder.scheme.body ∧
      node.type = function.binder.scheme.body ∧
      node.requirements = [] ∧
      node.coercions = [] ∧
      ExpressionFormHasRawType function.source
        (localSchemeInitializerContext function.definitionContext
          function.binder)
        node.form function.binder.scheme.body (.ordinary [])

namespace GeneralizedClosureCodeValid

private theorem parameterBodyTypes_eq
    {owner : Resolved.DeclarationId} {context finalContext : Context}
    {parameters : List TypedBinder} {parameterTypes : List Ty}
    (extension : MonoBindersExtend owner context parameters parameterTypes
      finalContext) :
    parameters.map (fun binder => binder.scheme.body) = parameterTypes := by
  induction extension with
  | nil => rfl
  | cons schemeEq _ _ induction =>
      simp [schemeEq, TypeSystem.Scheme.mono, induction]

/-- The principal scheme body of a retained generalized lambda is exactly
the function type determined by its retained parameter schemes and result
type. -/
theorem functionType_eq
    {function : GeneralizedClosure}
    (valid : GeneralizedClosureCodeValid function) :
    function.binder.scheme.body =
      .function
        (Ty.productMany
          (function.parameters.map (fun binder => binder.scheme.body)))
        function.resultType := by
  rcases valid.occurrence with
    ⟨node, _contains, formEq, _rawTypeEq, _typeEq, _requirementsEmpty,
      _coercionsEmpty, formTyping⟩
  rw [formEq] at formTyping
  generalize rawTypeEq : function.binder.scheme.body = rawType at formTyping
  cases formTyping with
  | @lambda _ _ _ _ parameterTypes _ _ _ _ parametersExtend _ _ =>
      have parameterTypesEq :
          function.parameters.map (fun binder => binder.scheme.body) =
            parameterTypes := parameterBodyTypes_eq parametersExtend
      exact congrArg
        (fun types => Ty.function (Ty.productMany types) function.resultType)
        parameterTypesEq.symm

end GeneralizedClosureCodeValid

/-- Runtime storage associated with one lexical local.  Ordinary cells carry
no principal descriptor and therefore require a monomorphic scheme.  A
generalized cell instead retains a descriptor whose stable identity and
principal scheme agree with the lexical entry. -/
inductive LocalCellStorage (id : Resolved.LocalId) (scheme : Scheme) :
    Cell → Prop where
  | ordinary
      {cell : Cell}
      (monomorphic : scheme.quantified = [])
      (descriptor_empty : cell.generalized = none) :
      LocalCellStorage id scheme cell
  | generalized
      {cell : Cell} {function : GeneralizedClosure}
      (descriptor : cell.generalized = some function)
      (binder_id : function.binder.id = id)
      (binder_scheme : function.binder.scheme = scheme) :
      LocalCellStorage id scheme cell

/-- Exact agreement between a lexical type scope, its location environment,
and the declared storage of those locations.  Initialized values are checked
by `HeapWellTyped`; keeping the two concerns separate permits cyclic closures. -/
inductive EnvironmentAgrees (heap : Heap) :
    Resolved.LocalScope Scheme → Environment → Prop where
  | nil : EnvironmentAgrees heap [] []
  | cons
      {scope : Resolved.LocalScope Scheme} {environment : Environment}
      {id : Resolved.LocalId} {scheme : Scheme} {location : Location}
      {cell : Cell}
      (read : Heap.Reads heap location cell)
      (cell_type : cell.type = scheme.body)
      (storage : LocalCellStorage id scheme cell)
      (tail : EnvironmentAgrees heap scope environment) :
      EnvironmentAgrees heap ((id, scheme) :: scope)
        ((id, location) :: environment)

/-- A stored generalized closure has valid principal code and its captured
locations agree with the lexical scope of its definition.  The ambient heap
context contributes only the whole-program signature catalog: cells remain in
the global heap while evaluation crosses function contexts. -/
structure GeneralizedClosureWellTyped (context : Context) (heap : Heap)
    (function : GeneralizedClosure) : Prop where
  same_signatures :
    function.definitionContext.signatures = context.signatures
  code : GeneralizedClosureCodeValid function
  captures : EnvironmentAgrees heap function.definitionContext.locals
    function.captured

mutual

  /-- Mathematical source values have source types independently of any
  executable type projection or evaluator result. -/
  inductive ValueHasType (context : Context) (heap : Heap) : Value → Ty → Prop where
    | unit : ValueHasType context heap .unit .unit
    | bool (value : Bool) : ValueHasType context heap (.bool value) .bool
    | word (value : Core.Word) : ValueHasType context heap (.word value) .word
    | integer (value : Int) : ValueHasType context heap (.integer value) .integer
    | string (bytes : Evm.Bytes) : ValueHasType context heap (.string bytes) .string
    /-- A value of a fixed-width integer type is the word that is canonical for
    the type: below `2^N` for `uintN`, sign-extended from bit `N - 1` for
    `intN`. -/
    | fixed {type : TypeSystem.FixedInteger} (value : Core.Word)
        (canonical : type.canonical value.val = true) :
        ValueHasType context heap (.word value) (.fixed type)
    | product
        {left right : Value} {leftType rightType : Ty}
        (left_typed : ValueHasType context heap left leftType)
        (right_typed : ValueHasType context heap right rightType) :
        ValueHasType context heap (.product left right)
          (.product leftType rightType)
    | proxy (inner : Ty) :
        ValueHasType context heap (.proxy inner) (.proxy inner)
    | constructed
        {instantiation : DataConstructorInstantiation}
        {arguments : List Value}
        (valid : DataConstructorInstantiation.Valid context instantiation)
        (arguments_typed :
          ValuesHaveTypes context heap arguments instantiation.payloadTypes) :
        ValueHasType context heap (.constructed instantiation arguments)
          instantiation.resultType
    | mapping
        {keyType valueType : Ty} {entries : List (Value × Value)}
        (entries_typed :
          MappingEntriesHaveTypes context heap entries keyType valueType) :
        ValueHasType context heap (.mapping keyType valueType entries)
          (.mapping keyType valueType)
    | closure
        {function : Closure}
        (same_signatures : function.context.signatures = context.signatures)
        (code : ClosureCodeValid function.context function)
        (evidence_covers : function.evidence.Covers function.context)
        (captures :
          EnvironmentAgrees heap function.context.locals function.captured) :
        ValueHasType context heap (.closure function)
          (.function
            (Ty.productMany
              (function.parameters.map (fun binder => binder.scheme.body)))
            function.resultType)
    | global
        {function : GlobalFunction}
        (valid : DeclarationInstantiation.Valid context function.instantiation)
        (evidence_covers : function.evidence.Covers
          ((Context.ofSignatures context.signatures).withAssumptions
            function.instantiation.predicates)) :
        ValueHasType context heap (.global function) function.instantiation.type
    | builtin (function : BuiltinFunction) :
        ValueHasType context heap (.builtin function) function.id.type
    /-- A memory array is typed by the heap cell it names, which holds its
    elements at `arrayObject element`. A later heap keeps every cell's type, so
    the reference keeps its type. -/
    | arrayRef
        {element : Ty} {location : Location} {cell : Cell}
        (read : Heap.Reads heap location cell)
        (cell_type : cell.type = Ty.arrayObject element) :
        ValueHasType context heap (.arrayRef element location) (Ty.array element)
    /-- Each element a memory array's cell holds has the array's element
    type. -/
    | arrayObject
        {element : Ty} {elements : List Value}
        (elements_typed : ValuesHaveTypes context heap elements
          (List.replicate elements.length element)) :
        ValueHasType context heap (.arrayObject element elements)
          (Ty.arrayObject element)
    /-- A slice is typed by its base, a memory array or a slice. Its start and
    length are the base's to check when the slice is made. -/
    | arraySlice
        {base : Value} {baseType : Ty} {start length : Nat}
        (base_typed : ValueHasType context heap base baseType)
        (allowed : baseType.arraySliceBaseAllowed = true) :
        ValueHasType context heap (.arraySlice base start length)
          (Ty.arraySlice baseType)
    /-- A memref is typed by the heap cell it names, as a memory array's
    reference is. Its position is the memref's maker's to check: arrays never
    grow or shrink, so the position stays below the length. -/
    | memref
        {element : Ty} {location : Location} {position : Nat} {cell : Cell}
        (read : Heap.Reads heap location cell)
        (cell_type : cell.type = Ty.arrayObject element) :
        ValueHasType context heap (.memref element location position) (Ty.memref element)
    | comptime
        {value : Value} {inner : Ty}
        (inner_typed : ValueHasType context heap value inner) :
        ValueHasType context heap value (.comptime inner)

  /-- Pointwise typing for constructor payloads and other fixed-shape value
  sequences. -/
  inductive ValuesHaveTypes (context : Context) (heap : Heap) :
      List Value → List Ty → Prop where
    | nil : ValuesHaveTypes context heap [] []
    | cons
        {value : Value} {values : List Value} {type : Ty} {types : List Ty}
        (head : ValueHasType context heap value type)
        (tail : ValuesHaveTypes context heap values types) :
        ValuesHaveTypes context heap (value :: values) (type :: types)

  /-- Every mathematical mapping entry has the mapping's declared key and
  value type. -/
  inductive MappingEntriesHaveTypes (context : Context) (heap : Heap) :
      List (Value × Value) → Ty → Ty → Prop where
    | nil (keyType valueType : Ty) :
        MappingEntriesHaveTypes context heap [] keyType valueType
    | cons
        {key value : Value} {entries : List (Value × Value)}
        {keyType valueType : Ty}
        (key_typed : ValueHasType context heap key keyType)
        (value_typed : ValueHasType context heap value valueType)
        (tail : MappingEntriesHaveTypes context heap entries keyType valueType) :
        MappingEntriesHaveTypes context heap ((key, value) :: entries)
          keyType valueType

end

/-- Source-ordered binder/value pairs agree with every binder's monomorphic
runtime body type in one heap world. -/
inductive BindingValuesHaveTypes (context : Context) (heap : Heap) :
    List (TypedBinder × Value) → Prop where
  | nil : BindingValuesHaveTypes context heap []
  | cons
      {binder : TypedBinder} {value : Value}
      {bindings : List (TypedBinder × Value)}
      (head : ValueHasType context heap value binder.scheme.body)
      (tail : BindingValuesHaveTypes context heap bindings) :
      BindingValuesHaveTypes context heap ((binder, value) :: bindings)

/-- Positive structural weight for source types, used only to justify
heap-world transport over the mutually inductive typing judgments. -/
def typeWeight : Ty → Nat
  | .variable _ | .parameter _ | .constructor _ | .error => 1
  | .application left right | .function left right | .product left right
  | .mapping left right => typeWeight left + typeWeight right + 1
  | .proxy inner | .comptime inner => typeWeight inner + 1

def typesWeight : List Ty → Nat
  | [] => 0
  | type :: types => typeWeight type + typesWeight types + 1

mutual

  /-- Structural weight which counts every recursively contained value and
  the type metadata that a value-typing derivation may traverse. -/
  def valueWeight : Value → Nat
    | .unit | .bool _ | .word _ | .integer _ | .string _ | .proxy _
    | .closure _ | .global _ | .builtin _ | .arrayRef _ _ | .memref _ _ _ => 1
    | .product left right => valueWeight left + valueWeight right + 1
    | .constructed instantiation arguments =>
        valuesWeight arguments + typesWeight instantiation.payloadTypes + 1
    | .mapping keyType valueType entries =>
        mappingEntriesWeight entries + typeWeight keyType + typeWeight valueType + 1
    | .arrayObject element elements =>
        valuesWeight elements + typesWeight (List.replicate elements.length element) + 1
    | .arraySlice base _ _ => valueWeight base + 1

  def valuesWeight : List Value → Nat
    | [] => 0
    | value :: values => valueWeight value + valuesWeight values + 1

  def mappingEntriesWeight : List (Value × Value) → Nat
    | [] => 0
    | (key, value) :: entries =>
        valueWeight key + valueWeight value + mappingEntriesWeight entries + 1

end

/-- An absent cell value is valid at every retained type; an initialized cell
must contain a value of that exact type. -/
inductive OptionalValueHasType (context : Context) (heap : Heap) :
    Option Value → Ty → Prop where
  | none (type : Ty) : OptionalValueHasType context heap none type
  | some {value : Value} {type : Ty}
      (typed : ValueHasType context heap value type) :
      OptionalValueHasType context heap (some value) type

/-- Optional generalized-cell metadata agrees with the cell's principal type.
The `none` case covers every ordinary mutable cell. -/
inductive OptionalGeneralizedClosureWellTyped
    (context : Context) (heap : Heap) :
    Option GeneralizedClosure → Ty → Prop where
  | none (type : Ty) :
      OptionalGeneralizedClosureWellTyped context heap none type
  | some {function : GeneralizedClosure}
      (typed : GeneralizedClosureWellTyped context heap function) :
      OptionalGeneralizedClosureWellTyped context heap (some function)
        function.binder.scheme.body

/-- One cell agrees with its retained annotation in the current heap world. -/
structure CellWellTyped (context : Context) (heap : Heap) (cell : Cell) : Prop where
  value : OptionalValueHasType context heap cell.value cell.type
  generalized : OptionalGeneralizedClosureWellTyped context heap
    cell.generalized cell.type

/-- Every cell is deeply typed in the same heap world. -/
def HeapWellTyped (context : Context) (heap : Heap) : Prop :=
  ∀ cell, cell ∈ heap.cells → CellWellTyped context heap cell

/-- Compatibility name for the strong heap extension relation used by dynamic
typing.  A later heap preserves both the declared type and the generalized
closure descriptor of every old location; only ordinary cell values may
change. -/
abbrev HeapTypesExtend (before after : Heap) : Prop :=
  HeapMetadataExtend before after

namespace HeapMetadataExtend

/-- View metadata-preserving growth through the established dynamic-typing
name.  The two relations are now definitionally identical. -/
theorem toTypes {before after : Heap}
    (extension : HeapMetadataExtend before after) :
    HeapTypesExtend before after :=
  extension

end HeapMetadataExtend

/-- A directional inclusion between the type worlds of two source contexts.
Lexical locals, trait assumptions, and solved requirements are deliberately
absent.  Closed declaration and constructor instances depend on the catalog
and rigid parameters; symbolic closures and proxies may additionally retain
lexical or body-wide residual inference variables. -/
structure TypeContextSupports (source target : Context) : Prop where
  signatures : target.signatures = source.signatures
  parameters : ∀ parameter, parameter ∈ source.typeParameters →
    parameter ∈ target.typeParameters
  parameterOwners : ∀ parameter, parameter ∈ source.typeParameters →
    target.currentDeclaration = some parameter.owner
  variables : ∀ metavariable, metavariable ∈ source.typeVariables →
    metavariable ∈ target.typeVariables
  residualVariables : source.residualTypeVariables = true →
    target.residualTypeVariables = true
  targetBinders : TypeParameterBindersWellFormed target

namespace TypeContextSupports

/-- Runtime contexts with the same declaration catalog support transport when
the source has no lexical flexible variables, both sides are closed with
respect to rigid declaration parameters, and the target admits residual
inference variables.  This is the cross-function runtime case after structural
generic instantiation. -/
theorem ofClosed
    {source target : Context}
    (signatures : target.signatures = source.signatures)
    (sourceClosed : source.typeParameters = [])
    (targetClosed : target.typeParameters = [])
    (sourceVariablesClosed : source.typeVariables = [])
    (targetResidualVariablesOpen : target.residualTypeVariables = true) :
    TypeContextSupports source target := by
  refine {
    signatures
    parameters := ?_
    parameterOwners := ?_
    variables := ?_
    residualVariables := ?_
    targetBinders := ?_
  }
  · intro parameter member
    simp [sourceClosed] at member
  · intro parameter member
    simp [sourceClosed] at member
  · intro metavariable member
    simp [sourceVariablesClosed] at member
  · intro sourceOpen
    exact targetResidualVariablesOpen
  · constructor
    · simp [targetClosed]
    · intro parameter member
      simp [targetClosed] at member

/-- Adding one lexical binder leaves the source type world unchanged. -/
theorem ofBinderExtendsForward
    {owner : Resolved.DeclarationId} {source target : Context}
    {binder : TypedBinder}
    (extension : BinderExtends owner source binder target) :
    TypeContextSupports source target := by
  cases extension with
  | intro wellFormed fresh =>
      exact {
        signatures := rfl
        parameters := fun _ member => member
        parameterOwners := fun parameter member =>
          wellFormed.scheme.binders.2 parameter member
        variables := fun _ member => member
        residualVariables := fun sourceOpen => sourceOpen
        targetBinders := wellFormed.scheme.binders
      }

/-- Removing the most recent lexical binder also leaves the source type world
unchanged. -/
theorem ofBinderExtendsBackward
    {owner : Resolved.DeclarationId} {source target : Context}
    {binder : TypedBinder}
    (extension : BinderExtends owner source binder target) :
    TypeContextSupports target source := by
  cases extension with
  | intro wellFormed fresh =>
      exact {
        signatures := rfl
        parameters := fun _ member => member
        parameterOwners := fun parameter member =>
          wellFormed.scheme.binders.2 parameter member
        variables := fun _ member => member
        residualVariables := fun sourceOpen => sourceOpen
        targetBinders := wellFormed.scheme.binders
      }

/-- Every flexible variable admitted by the source occurrence scope is also
admitted by a supporting target context. -/
theorem admissibleVariables
    {source target : Context} (supports : TypeContextSupports source target)
    {type : Ty} {metavariable : TypeVarId}
    (member : metavariable ∈ admissibleTypeVariables source type) :
    metavariable ∈ admissibleTypeVariables target type := by
  cases sourceOpen : source.residualTypeVariables with
  | false =>
      have sourceMember : metavariable ∈ source.typeVariables := by
        simpa [admissibleTypeVariables, sourceOpen] using member
      exact List.mem_append_left _
        (supports.variables metavariable sourceMember)
  | true =>
      have targetOpen := supports.residualVariables sourceOpen
      simp only [admissibleTypeVariables, sourceOpen, ↓reduceIte, targetOpen,
        List.mem_append] at member ⊢
      exact member.elim (fun sourceMember =>
        .inl (supports.variables metavariable sourceMember)) .inr

end TypeContextSupports

/-- Well-scoped types can be moved into any context which supports their
catalog and rigid binders. -/
theorem TypeWellScoped.transportContext
    {source target : Context} {flexible : List TypeVarId} {type : Ty}
    (supports : TypeContextSupports source target)
    (wellScoped : TypeWellScoped source flexible type) :
    TypeWellScoped target flexible type := by
  refine TypeWellScoped.rec
    (motive_1 := fun type _ => TypeWellScoped target flexible type)
    (motive_2 := fun types _ => TypesWellScoped target flexible types)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ wellScoped
  · intro metavariable bound
    exact .variable bound
  · intro parameter bound owned
    exact .parameter (supports.parameters parameter bound)
      (supports.parameterOwners parameter bound)
  · intro builtin
    exact .builtin builtin
  · intro dataType arguments cataloged arity _ argumentsInduction
    exact .nominal dataType arguments
      (by simpa [supports.signatures] using cataloged) arity
      argumentsInduction
  · intro contract arguments cataloged arity _ argumentsInduction
    exact .contractNominal contract arguments
      (by simpa [supports.signatures] using cataloged) arity
      argumentsInduction
  · intro parameter result _ _ parameterInduction resultInduction
    exact .function parameterInduction resultInduction
  · intro left right _ _ leftInduction rightInduction
    exact .product leftInduction rightInduction
  · intro key value _ _ keyInduction valueInduction
    exact .mapping keyInduction valueInduction
  · intro inner _ innerInduction
    exact .proxy innerInduction
  · intro inner _ innerInduction
    exact .comptime innerInduction
  · intro element _ elementInduction
    exact .array elementInduction
  · intro base _ baseInduction
    exact .arraySlice baseInduction
  · intro referenced _ referencedInduction
    exact .memref referencedInduction
  · exact .nil
  · intro head tail _ _ headInduction tailInduction
    exact .cons headInduction tailInduction

theorem TypesWellScoped.transportContext
    {source target : Context} {flexible : List TypeVarId} {types : List Ty}
    (supports : TypeContextSupports source target)
    (wellScoped : TypesWellScoped source flexible types) :
    TypesWellScoped target flexible types := by
  refine TypesWellScoped.rec
    (motive_1 := fun type _ => TypeWellScoped target flexible type)
    (motive_2 := fun types _ => TypesWellScoped target flexible types)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ wellScoped
  · intro metavariable bound
    exact .variable bound
  · intro parameter bound owned
    exact .parameter (supports.parameters parameter bound)
      (supports.parameterOwners parameter bound)
  · intro builtin
    exact .builtin builtin
  · intro dataType arguments cataloged arity _ argumentsInduction
    exact .nominal dataType arguments
      (by simpa [supports.signatures] using cataloged) arity
      argumentsInduction
  · intro contract arguments cataloged arity _ argumentsInduction
    exact .contractNominal contract arguments
      (by simpa [supports.signatures] using cataloged) arity
      argumentsInduction
  · intro parameter result _ _ parameterInduction resultInduction
    exact .function parameterInduction resultInduction
  · intro left right _ _ leftInduction rightInduction
    exact .product leftInduction rightInduction
  · intro key value _ _ keyInduction valueInduction
    exact .mapping keyInduction valueInduction
  · intro inner _ innerInduction
    exact .proxy innerInduction
  · intro inner _ innerInduction
    exact .comptime innerInduction
  · intro element _ elementInduction
    exact .array elementInduction
  · intro base _ baseInduction
    exact .arraySlice baseInduction
  · intro referenced _ referencedInduction
    exact .memref referencedInduction
  · exact .nil
  · intro head tail _ _ headInduction tailInduction
    exact .cons headInduction tailInduction

namespace TypeWellFormed

theorem transportContext
    {source target : Context} {type : Ty}
    (supports : TypeContextSupports source target)
    (wellFormed : TypeWellFormed source type) :
    TypeWellFormed target type := {
  binders := supports.targetBinders
  typeWellScoped := TypeWellScoped.transportContext supports
    wellFormed.typeWellScoped
}

end TypeWellFormed

namespace TypeAdmissible

/-- Occurrence types, including residual symbolic types, transport only to a
context which supports their complete flexible-variable scope. -/
theorem transportContext
    {source target : Context} {type : Ty}
    (supports : TypeContextSupports source target)
    (admissible : TypeAdmissible source type) :
    TypeAdmissible target type := {
  binders := supports.targetBinders
  typeWellScoped := TypeWellScoped.weakenTo
    (fun _ member => supports.admissibleVariables member)
    (TypeWellScoped.transportContext supports admissible.typeWellScoped)
}

end TypeAdmissible

namespace DeclarationInstantiation.Valid

theorem transportContext
    {source target : Context}
    {instantiation : DeclarationInstantiation}
    (supports : TypeContextSupports source target)
    (valid : DeclarationInstantiation.Valid source instantiation) :
    DeclarationInstantiation.Valid target instantiation := by
  cases valid with
  | intro signature signature_mem declaration_eq substitution_exact
      substitution_range type_eq predicates_eq parameterComptime_eq
      returnComptime_eq =>
      exact .intro signature
        (by simpa [supports.signatures] using signature_mem)
        declaration_eq substitution_exact
        (fun parameter replacement member =>
          TypeWellFormed.transportContext supports
            (substitution_range parameter replacement member))
        type_eq predicates_eq parameterComptime_eq returnComptime_eq

end DeclarationInstantiation.Valid

namespace DataConstructorInstantiation.Valid

theorem transportContext
    {source target : Context}
    {instantiation : DataConstructorInstantiation}
    (supports : TypeContextSupports source target)
    (valid : DataConstructorInstantiation.Valid source instantiation) :
    DataConstructorInstantiation.Valid target instantiation := by
  cases valid with
  | intro dataType signature dataType_mem signature_mem signature_owner
      constructor_eq substitution_exact substitution_range payloadTypes_eq
      resultType_eq =>
      exact .intro dataType signature
        (by simpa [supports.signatures] using dataType_mem)
        signature_mem signature_owner constructor_eq substitution_exact
        (fun parameter replacement member =>
          TypeWellFormed.transportContext supports
            (substitution_range parameter replacement member))
        payloadTypes_eq resultType_eq

end DataConstructorInstantiation.Valid

namespace EnvironmentAgrees

/-- Agreement exposes a readable cell for every first-match lexical lookup. -/
theorem lookup
    {heap : Heap} {scope : Resolved.LocalScope Scheme}
    {environment : Environment}
    (agrees : EnvironmentAgrees heap scope environment)
    {id : Resolved.LocalId} {scheme : Scheme}
    (staticLookup : Resolved.LocalScope.Lookup scope id scheme) :
    ∃ location cell,
      Environment.LooksUp environment id location ∧
      Heap.Reads heap location cell ∧
      cell.type = scheme.body ∧
      LocalCellStorage id scheme cell := by
  induction agrees with
  | nil => cases staticLookup
  | @cons scope environment headId headScheme location cell read cell_type
      storage tail ih =>
      cases staticLookup with
      | head => exact ⟨location, cell, .head, read, cell_type, storage⟩
      | tail different found =>
          rcases ih found with
            ⟨foundLocation, foundCell, envLookup, heapRead, typeEq, storage⟩
          exact ⟨foundLocation, foundCell, .tail different envLookup, heapRead,
            typeEq, storage⟩

/-- Reading a descriptor-free local recovers the monomorphic lexical branch. -/
theorem lookup_monomorphic_of_descriptor_empty
    {heap : Heap} {scope : Resolved.LocalScope Scheme}
    {environment : Environment}
    (agrees : EnvironmentAgrees heap scope environment)
    {id : Resolved.LocalId} {scheme : Scheme}
    {location : Location} {cell : Cell}
    (staticLookup : Resolved.LocalScope.Lookup scope id scheme)
    (dynamicLookup : Environment.LooksUp environment id location)
    (read : Heap.Reads heap location cell)
    (descriptor_empty : cell.generalized = none) :
    scheme.quantified = [] := by
  rcases agrees.lookup staticLookup with
    ⟨typedLocation, typedCell, typedLookup, typedRead, _cellType, storage⟩
  have location_eq := dynamicLookup.functional typedLookup
  subst typedLocation
  have cell_eq := read.functional typedRead
  subst typedCell
  cases storage with
  | ordinary monomorphic _ => exact monomorphic
  | generalized descriptor _ _ =>
      rw [descriptor_empty] at descriptor
      cases descriptor

/-- Reading a generalized descriptor recovers its lexical identity and
principal scheme. -/
theorem lookup_generalized
    {heap : Heap} {scope : Resolved.LocalScope Scheme}
    {environment : Environment}
    (agrees : EnvironmentAgrees heap scope environment)
    {id : Resolved.LocalId} {scheme : Scheme}
    {location : Location} {cell : Cell} {function : GeneralizedClosure}
    (staticLookup : Resolved.LocalScope.Lookup scope id scheme)
    (dynamicLookup : Environment.LooksUp environment id location)
    (read : Heap.Reads heap location cell)
    (descriptor : cell.generalized = some function) :
    function.binder.id = id ∧ function.binder.scheme = scheme := by
  rcases agrees.lookup staticLookup with
    ⟨typedLocation, typedCell, typedLookup, typedRead, _cellType, storage⟩
  have location_eq := dynamicLookup.functional typedLookup
  subst typedLocation
  have cell_eq := read.functional typedRead
  subst typedCell
  cases storage with
  | ordinary _ descriptor_empty =>
      rw [descriptor_empty] at descriptor
      cases descriptor
  | generalized stored storedId storedScheme =>
      have function_eq : _ = function := Option.some.inj (stored.symm.trans descriptor)
      subst function
      exact ⟨storedId, storedScheme⟩

/-- Preserving location types preserves lexical/heap agreement. -/
theorem mono
    {before after : Heap} {scope : Resolved.LocalScope Scheme}
    {environment : Environment}
    (extension : HeapTypesExtend before after)
    (agrees : EnvironmentAgrees before scope environment) :
    EnvironmentAgrees after scope environment := by
  induction agrees with
  | nil => exact .nil
  | @cons scope environment id scheme location cell read cell_type storage _ ih =>
      rcases extension _ _ read with
        ⟨updatedCell, updatedRead, updatedType, updatedDescriptor⟩
      have updatedStorage : LocalCellStorage id scheme updatedCell := by
        cases storage with
        | ordinary monomorphic descriptor_empty =>
            exact .ordinary monomorphic
              (updatedDescriptor.trans descriptor_empty)
        | generalized descriptor binder_id binder_scheme =>
            exact .generalized (updatedDescriptor.trans descriptor) binder_id
              binder_scheme
      exact .cons updatedRead (updatedType.trans cell_type) updatedStorage ih

end EnvironmentAgrees

namespace HeapTypesExtend

theorem refl (heap : Heap) : HeapTypesExtend heap heap := by
  exact HeapMetadataExtend.refl heap

theorem trans {first middle last : Heap}
    (left : HeapTypesExtend first middle)
    (right : HeapTypesExtend middle last) :
    HeapTypesExtend first last :=
  HeapMetadataExtend.trans left right

theorem of_allocation
    {before after : Heap} {type : Ty} {value : Option Value}
    {location : Location}
    (allocation : Heap.Allocates before type value location after) :
    HeapTypesExtend before after :=
  HeapMetadataExtend.of_allocation allocation

theorem of_generalized_allocation
    {before after : Heap} {function : GeneralizedClosure}
    {location : Location}
    (allocation : Heap.AllocatesGeneralized before function location after) :
    HeapTypesExtend before after :=
  HeapMetadataExtend.of_generalized_allocation allocation

theorem of_copy
    {before after : Heap} {copied : Cell} {location : Location}
    (allocation : Heap.AllocatesCopy before copied location after) :
    HeapTypesExtend before after :=
  HeapMetadataExtend.of_copy allocation

theorem of_write
    {before after : Heap} {writtenLocation : Location}
    {value : Option Value}
    (write : Heap.Writes before writtenLocation value after) :
    HeapTypesExtend before after :=
  HeapMetadataExtend.of_write write

end HeapTypesExtend

namespace GeneralizedClosureWellTyped

/-- Principal closure typing is stable under a supported change of the
ambient static type world.  Its definition context and captured scope remain
unchanged. -/
theorem transportContext
    {source target : Context} {heap : Heap}
    {function : GeneralizedClosure}
    (supports : TypeContextSupports source target)
    (typed : GeneralizedClosureWellTyped source heap function) :
    GeneralizedClosureWellTyped target heap function := {
  same_signatures := typed.same_signatures.trans supports.signatures.symm
  code := typed.code
  captures := typed.captures
}

/-- Generalized closure typing depends on captured cell types, so it is
monotone under the same heap extension as ordinary closure typing. -/
theorem mono
    {context : Context} {before after : Heap}
    {function : GeneralizedClosure}
    (extension : HeapTypesExtend before after)
    (typed : GeneralizedClosureWellTyped context before function) :
    GeneralizedClosureWellTyped context after function := {
  same_signatures := typed.same_signatures
  code := typed.code
  captures := typed.captures.mono extension
}

end GeneralizedClosureWellTyped

mutual

  /-- Value typing depends only on retained cell types, so it is monotone under
  a heap extension which preserves those types. -/
  theorem ValueHasType.mono
      {context : Context} {before after : Heap} {value : Value} {type : Ty}
      (extension : HeapTypesExtend before after)
      (typed : ValueHasType context before value type) :
      ValueHasType context after value type := by
    cases typed with
    | unit => exact .unit
    | bool value => exact .bool value
    | word value => exact .word value
    | integer value => exact .integer value
    | string bytes => exact .string bytes
    | fixed value canonical => exact .fixed value canonical
    | product left_typed right_typed =>
        exact .product (ValueHasType.mono extension left_typed)
          (ValueHasType.mono extension right_typed)
    | proxy inner => exact .proxy inner
    | constructed valid arguments_typed =>
        exact .constructed valid (ValuesHaveTypes.mono extension arguments_typed)
    | mapping entries_typed =>
        exact .mapping (MappingEntriesHaveTypes.mono extension entries_typed)
    | closure same_signatures code evidence_covers captures =>
        exact .closure same_signatures code evidence_covers
          (captures.mono extension)
    | global valid evidence_covers => exact .global valid evidence_covers
    | builtin function => exact .builtin function
    | arrayRef read cell_type =>
        rcases extension _ _ read with ⟨updatedCell, updatedRead, updatedType, _⟩
        exact .arrayRef updatedRead (updatedType.trans cell_type)
    | arrayObject elements_typed =>
        exact .arrayObject (ValuesHaveTypes.mono extension elements_typed)
    | arraySlice base_typed allowed =>
        exact .arraySlice (ValueHasType.mono extension base_typed) allowed
    | memref read cell_type =>
        rcases extension _ _ read with ⟨updatedCell, updatedRead, updatedType, _⟩
        exact .memref updatedRead (updatedType.trans cell_type)
    | comptime inner_typed =>
        exact .comptime (ValueHasType.mono extension inner_typed)
    termination_by valueWeight value + typeWeight type
    decreasing_by
      all_goals
        simp_all [valueWeight, typeWeight, Ty.arraySlice] <;> omega

  theorem ValuesHaveTypes.mono
      {context : Context} {before after : Heap}
      {values : List Value} {types : List Ty}
      (extension : HeapTypesExtend before after)
      (typed : ValuesHaveTypes context before values types) :
      ValuesHaveTypes context after values types := by
    cases typed with
    | nil => exact .nil
    | cons head tail =>
        exact .cons (ValueHasType.mono extension head)
          (ValuesHaveTypes.mono extension tail)
    termination_by valuesWeight values + typesWeight types
    decreasing_by
      all_goals
        simp_all [valuesWeight, typesWeight] <;> omega

  theorem MappingEntriesHaveTypes.mono
      {context : Context} {before after : Heap}
      {entries : List (Value × Value)} {keyType valueType : Ty}
      (extension : HeapTypesExtend before after)
      (typed : MappingEntriesHaveTypes context before entries keyType valueType) :
      MappingEntriesHaveTypes context after entries keyType valueType := by
    cases typed with
    | nil keyType valueType => exact .nil keyType valueType
    | cons key_typed value_typed tail =>
        exact .cons (ValueHasType.mono extension key_typed)
          (ValueHasType.mono extension value_typed)
          (MappingEntriesHaveTypes.mono extension tail)
    termination_by
      mappingEntriesWeight entries + typeWeight keyType + typeWeight valueType
    decreasing_by
      all_goals
        simp_all [mappingEntriesWeight] <;> omega

end

mutual

  /-- Deep value typing is invariant under a supported change of static type
  context.  The heap itself is unchanged. -/
  theorem ValueHasType.transportContext
      {source target : Context} {heap : Heap} {value : Value} {type : Ty}
      (supports : TypeContextSupports source target)
      (typed : ValueHasType source heap value type) :
      ValueHasType target heap value type := by
    cases typed with
    | unit => exact .unit
    | bool value => exact .bool value
    | word value => exact .word value
    | integer value => exact .integer value
    | string bytes => exact .string bytes
    | fixed value canonical => exact .fixed value canonical
    | product left_typed right_typed =>
        exact .product
          (ValueHasType.transportContext supports left_typed)
          (ValueHasType.transportContext supports right_typed)
    | proxy inner => exact .proxy inner
    | constructed valid arguments_typed =>
        exact .constructed
          (DataConstructorInstantiation.Valid.transportContext supports valid)
          (ValuesHaveTypes.transportContext supports arguments_typed)
    | mapping entries_typed =>
        exact .mapping
          (MappingEntriesHaveTypes.transportContext supports entries_typed)
    | closure same_signatures code evidence_covers captures =>
        exact .closure (same_signatures.trans supports.signatures.symm) code
          evidence_covers captures
    | global valid evidence_covers =>
        exact .global
          (DeclarationInstantiation.Valid.transportContext supports valid)
          (by simpa [supports.signatures] using evidence_covers)
    | builtin function => exact .builtin function
    | arrayRef read cell_type => exact .arrayRef read cell_type
    | arrayObject elements_typed =>
        exact .arrayObject (ValuesHaveTypes.transportContext supports elements_typed)
    | arraySlice base_typed allowed =>
        exact .arraySlice (ValueHasType.transportContext supports base_typed) allowed
    | memref read cell_type => exact .memref read cell_type
    | comptime inner_typed =>
        exact .comptime (ValueHasType.transportContext supports inner_typed)
    termination_by valueWeight value + typeWeight type
    decreasing_by
      all_goals
        simp_all [valueWeight, typeWeight, Ty.arraySlice] <;> omega

  theorem ValuesHaveTypes.transportContext
      {source target : Context} {heap : Heap}
      {values : List Value} {types : List Ty}
      (supports : TypeContextSupports source target)
      (typed : ValuesHaveTypes source heap values types) :
      ValuesHaveTypes target heap values types := by
    cases typed with
    | nil => exact .nil
    | cons head tail =>
        exact .cons (ValueHasType.transportContext supports head)
          (ValuesHaveTypes.transportContext supports tail)
    termination_by valuesWeight values + typesWeight types
    decreasing_by
      all_goals
        simp_all [valuesWeight, typesWeight] <;> omega

  theorem MappingEntriesHaveTypes.transportContext
      {source target : Context} {heap : Heap}
      {entries : List (Value × Value)} {keyType valueType : Ty}
      (supports : TypeContextSupports source target)
      (typed : MappingEntriesHaveTypes source heap entries keyType valueType) :
      MappingEntriesHaveTypes target heap entries keyType valueType := by
    cases typed with
    | nil keyType valueType => exact .nil keyType valueType
    | cons key_typed value_typed tail =>
        exact .cons
          (ValueHasType.transportContext supports key_typed)
          (ValueHasType.transportContext supports value_typed)
          (MappingEntriesHaveTypes.transportContext supports tail)
    termination_by
      mappingEntriesWeight entries + typeWeight keyType + typeWeight valueType
    decreasing_by
      all_goals
        simp_all [mappingEntriesWeight] <;> omega

end

namespace BindingValuesHaveTypes

theorem transportContext
    {source target : Context} {heap : Heap}
    {bindings : List (TypedBinder × Value)}
    (supports : TypeContextSupports source target)
    (typed : BindingValuesHaveTypes source heap bindings) :
    BindingValuesHaveTypes target heap bindings := by
  induction typed with
  | nil => exact .nil
  | cons head tail induction =>
      exact .cons (ValueHasType.transportContext supports head) induction

theorem transportClosed
    {source target : Context} {heap : Heap}
    {bindings : List (TypedBinder × Value)}
    (signatures : target.signatures = source.signatures)
    (sourceClosed : source.typeParameters = [])
    (targetClosed : target.typeParameters = [])
    (sourceVariablesClosed : source.typeVariables = [])
    (targetResidualVariablesOpen : target.residualTypeVariables = true)
    (typed : BindingValuesHaveTypes source heap bindings) :
    BindingValuesHaveTypes target heap bindings :=
  typed.transportContext
    (TypeContextSupports.ofClosed signatures sourceClosed targetClosed
      sourceVariablesClosed targetResidualVariablesOpen)

theorem mono
    {context : Context} {before after : Heap}
    {bindings : List (TypedBinder × Value)}
    (extension : HeapTypesExtend before after)
    (typed : BindingValuesHaveTypes context before bindings) :
    BindingValuesHaveTypes context after bindings := by
  induction typed with
  | nil => exact .nil
  | cons head _ induction => exact .cons (head.mono extension) induction

end BindingValuesHaveTypes

namespace OptionalValueHasType

theorem transportContext
    {source target : Context} {heap : Heap}
    {value : Option Value} {type : Ty}
    (supports : TypeContextSupports source target)
    (typed : OptionalValueHasType source heap value type) :
    OptionalValueHasType target heap value type := by
  cases typed with
  | none type => exact .none type
  | some typed =>
      exact .some (ValueHasType.transportContext supports typed)

theorem mono
    {context : Context} {before after : Heap}
    {value : Option Value} {type : Ty}
    (extension : HeapTypesExtend before after)
    (typed : OptionalValueHasType context before value type) :
    OptionalValueHasType context after value type := by
  cases typed with
  | none type => exact .none type
  | some typed => exact .some (typed.mono extension)

end OptionalValueHasType

namespace OptionalGeneralizedClosureWellTyped

theorem transportContext
    {source target : Context} {heap : Heap}
    {function : Option GeneralizedClosure} {type : Ty}
    (supports : TypeContextSupports source target)
    (typed : OptionalGeneralizedClosureWellTyped source heap function type) :
    OptionalGeneralizedClosureWellTyped target heap function type := by
  cases typed with
  | none type => exact .none type
  | some typed => exact .some (typed.transportContext supports)

theorem mono
    {context : Context} {before after : Heap}
    {function : Option GeneralizedClosure} {type : Ty}
    (extension : HeapTypesExtend before after)
    (typed : OptionalGeneralizedClosureWellTyped context before function type) :
    OptionalGeneralizedClosureWellTyped context after function type := by
  cases typed with
  | none type => exact .none type
  | some typed => exact .some (typed.mono extension)

/-- A present descriptor exposes both its principal cell type and its deep
typing witness. -/
theorem some_inv
    {context : Context} {heap : Heap}
    {function : GeneralizedClosure} {type : Ty}
    (typed : OptionalGeneralizedClosureWellTyped context heap
      (Option.some function) type) :
    type = function.binder.scheme.body ∧
      GeneralizedClosureWellTyped context heap function := by
  cases typed with
  | some functionTyped => exact ⟨rfl, functionTyped⟩

end OptionalGeneralizedClosureWellTyped

namespace CellWellTyped

theorem transportContext
    {source target : Context} {heap : Heap} {cell : Cell}
    (supports : TypeContextSupports source target)
    (typed : CellWellTyped source heap cell) :
    CellWellTyped target heap cell :=
  ⟨typed.value.transportContext supports,
    typed.generalized.transportContext supports⟩

theorem mono
    {context : Context} {before after : Heap} {cell : Cell}
    (extension : HeapTypesExtend before after)
    (typed : CellWellTyped context before cell) :
    CellWellTyped context after cell :=
  ⟨typed.value.mono extension, typed.generalized.mono extension⟩

/-- Reading present generalized metadata from a typed cell recovers its
principal type and deep descriptor typing. -/
theorem generalized_inv
    {context : Context} {heap : Heap} {cell : Cell}
    {function : GeneralizedClosure}
    (typed : CellWellTyped context heap cell)
    (present : cell.generalized = Option.some function) :
    cell.type = function.binder.scheme.body ∧
      GeneralizedClosureWellTyped context heap function := by
  have metadata : OptionalGeneralizedClosureWellTyped context heap
      (Option.some function) cell.type := by
    simpa [present] using typed.generalized
  exact metadata.some_inv

end CellWellTyped

/-- Every word is canonical for `uint256`. -/
theorem uint256_word_canonical (word : Core.Word) :
    TypeSystem.FixedInteger.uint256.canonical word.val = true := by
  have bound : word.val < 2 ^ 256 := word.isLt
  show decide (word.val < 2 ^ 256) = true
  exact decide_eq_true bound

namespace ValuesHaveTypes

/-- `n` copies of a value of one type have that type `n` times. -/
theorem replicate {context : Context} {heap : Heap} {value : Value} {type : Ty}
    (typed : ValueHasType context heap value type) :
    ∀ count, ValuesHaveTypes context heap (List.replicate count value)
      (List.replicate count type)
  | 0 => .nil
  | count + 1 => .cons typed (replicate typed count)

theorem transportClosed
    {source target : Context} {heap : Heap}
    {values : List Value} {types : List Ty}
    (signatures : target.signatures = source.signatures)
    (sourceClosed : source.typeParameters = [])
    (targetClosed : target.typeParameters = [])
    (sourceVariablesClosed : source.typeVariables = [])
    (targetResidualVariablesOpen : target.residualTypeVariables = true)
    (typed : ValuesHaveTypes source heap values types) :
    ValuesHaveTypes target heap values types :=
  ValuesHaveTypes.transportContext
    (TypeContextSupports.ofClosed signatures sourceClosed targetClosed
      sourceVariablesClosed targetResidualVariablesOpen) typed

theorem length_eq
    {context : Context} {heap : Heap}
    {values : List Value} {types : List Ty}
    (typed : ValuesHaveTypes context heap values types) :
    values.length = types.length := by
  cases typed with
  | nil => rfl
  | cons _ tail => simp [length_eq tail]

theorem member
    {context : Context} {heap : Heap}
    {values : List Value} {types : List Ty}
    (typed : ValuesHaveTypes context heap values types)
    {index : Nat} {value : Value} {type : Ty}
    (value_at : values[index]? = some value)
    (type_at : types[index]? = some type) :
    ValueHasType context heap value type := by
  cases typed with
  | nil => simp at value_at
  | cons head tail =>
      cases index with
      | zero =>
          simp at value_at type_at
          subst value
          subst type
          exact head
      | succ index =>
          simp only [List.getElem?_cons_succ] at value_at type_at
          exact member tail value_at type_at

end ValuesHaveTypes

/-- An array object of `count` copies of one element value has its object
type. -/
theorem ValueHasType.arrayObject_replicate {context : Context} {heap : Heap}
    {element : Ty} {zero : Value} (typed : ValueHasType context heap zero element)
    (count : Nat) :
    ValueHasType context heap (.arrayObject element (List.replicate count zero))
      (Ty.arrayObject element) :=
  .arrayObject (by rw [List.length_replicate]; exact ValuesHaveTypes.replicate typed count)

/-- Values typed at copies of one type are an array object of that type. -/
theorem ValueHasType.arrayObject_of_values {context : Context} {heap : Heap}
    {element : Ty} {values : List Value} {count : Nat}
    (typed : ValuesHaveTypes context heap values (List.replicate count element)) :
    ValueHasType context heap (.arrayObject element values) (Ty.arrayObject element) := by
  have countEq : values.length = count := by
    simpa using typed.length_eq
  subst countEq
  exact .arrayObject typed

namespace ValueHasType

theorem transportClosed
    {source target : Context} {heap : Heap} {value : Value} {type : Ty}
    (signatures : target.signatures = source.signatures)
    (sourceClosed : source.typeParameters = [])
    (targetClosed : target.typeParameters = [])
    (sourceVariablesClosed : source.typeVariables = [])
    (targetResidualVariablesOpen : target.residualTypeVariables = true)
    (typed : ValueHasType source heap value type) :
    ValueHasType target heap value type :=
  ValueHasType.transportContext
    (TypeContextSupports.ofClosed signatures sourceClosed targetClosed
      sourceVariablesClosed targetResidualVariablesOpen) typed

theorem iff_of_binderExtends
    {owner : Resolved.DeclarationId} {source target : Context}
    {binder : TypedBinder} {heap : Heap} {value : Value} {type : Ty}
    (extension : BinderExtends owner source binder target) :
    ValueHasType source heap value type ↔
      ValueHasType target heap value type := by
  constructor
  · exact ValueHasType.transportContext
      (TypeContextSupports.ofBinderExtendsForward extension)
  · exact ValueHasType.transportContext
      (TypeContextSupports.ofBinderExtendsBackward extension)

theorem product_inv
    {context : Context} {heap : Heap}
    {left right : Value} {leftType rightType : Ty}
    (typed : ValueHasType context heap (.product left right)
      (.product leftType rightType)) :
    ValueHasType context heap left leftType ∧
      ValueHasType context heap right rightType := by
  cases typed with
  | product left_typed right_typed => exact ⟨left_typed, right_typed⟩

theorem constructed_inv
    {context : Context} {heap : Heap}
    {instantiation : DataConstructorInstantiation}
    {arguments : List Value} {type : Ty}
    (typed : ValueHasType context heap
      (.constructed instantiation arguments) type) :
    (type = instantiation.resultType ∧
      DataConstructorInstantiation.Valid context instantiation ∧
      ValuesHaveTypes context heap arguments instantiation.payloadTypes) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.constructed instantiation arguments) inner) := by
  cases typed with
  | constructed valid arguments_typed =>
      exact .inl ⟨rfl, valid, arguments_typed⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

theorem mapping_inv
    {context : Context} {heap : Heap}
    {keyType valueType : Ty} {entries : List (Value × Value)}
    {type : Ty}
    (typed : ValueHasType context heap
      (.mapping keyType valueType entries) type) :
    type = .mapping keyType valueType ∨
      ∃ inner, type = .comptime inner ∧
        ValueHasType context heap (.mapping keyType valueType entries) inner := by
  cases typed with
  | mapping _ => exact .inl rfl
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

theorem closure_inv
    {context : Context} {heap : Heap}
    {function : Closure} {type : Ty}
    (typed : ValueHasType context heap (.closure function) type) :
    (type = .function
        (Ty.productMany
          (function.parameters.map (fun binder => binder.scheme.body)))
        function.resultType ∧
      function.context.signatures = context.signatures ∧
      ClosureCodeValid function.context function ∧
      function.evidence.Covers function.context ∧
      EnvironmentAgrees heap function.context.locals function.captured) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.closure function) inner) := by
  cases typed with
  | closure same_signatures code evidence_covers captures =>
      exact .inl ⟨rfl, same_signatures, code, evidence_covers, captures⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

/-- At its ordinary function type a closure exposes exact code provenance and
capture agreement; a staging wrapper cannot inhabit this outer type. -/
theorem closure_function_inv
    {context : Context} {heap : Heap} {function : Closure}
    {parameter result : Ty}
    (typed : ValueHasType context heap (.closure function)
      (.function parameter result)) :
    parameter = Ty.productMany
        (function.parameters.map (fun binder => binder.scheme.body)) ∧
      result = function.resultType ∧
      function.context.signatures = context.signatures ∧
      ClosureCodeValid function.context function ∧
      function.evidence.Covers function.context ∧
      EnvironmentAgrees heap function.context.locals function.captured := by
  cases typed with
  | closure same_signatures code evidence_covers captures =>
      exact ⟨rfl, rfl, same_signatures, code, evidence_covers, captures⟩

/-- Mapping values expose the typing of every retained entry. -/
theorem mapping_exact_inv
    {context : Context} {heap : Heap}
    {keyType valueType : Ty} {entries : List (Value × Value)}
    (typed : ValueHasType context heap (.mapping keyType valueType entries)
      (.mapping keyType valueType)) :
    MappingEntriesHaveTypes context heap entries keyType valueType := by
  cases typed with
  | mapping entries_typed => exact entries_typed

theorem global_inv
    {context : Context} {heap : Heap}
    {function : GlobalFunction} {type : Ty}
    (typed : ValueHasType context heap (.global function) type) :
    (type = function.instantiation.type ∧
      DeclarationInstantiation.Valid context function.instantiation ∧
      function.evidence.Covers
        ((Context.ofSignatures context.signatures).withAssumptions
          function.instantiation.predicates)) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.global function) inner) := by
  cases typed with
  | global valid evidence_covers =>
      exact .inl ⟨rfl, valid, evidence_covers⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

theorem builtin_inv
    {context : Context} {heap : Heap}
    {function : BuiltinFunction} {type : Ty}
    (typed : ValueHasType context heap (.builtin function) type) :
    type = function.id.type ∨
      (∃ inner, type = .comptime inner ∧
        ValueHasType context heap (.builtin function) inner) := by
  cases typed with
  | builtin function => exact .inl rfl
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

/-- A memory array names a heap cell that holds its elements. -/
theorem arrayRef_inv
    {context : Context} {heap : Heap}
    {element : Ty} {location : Location} {type : Ty}
    (typed : ValueHasType context heap (.arrayRef element location) type) :
    (type = Ty.array element ∧
      ∃ cell, Heap.Reads heap location cell ∧ cell.type = Ty.arrayObject element) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.arrayRef element location) inner) := by
  cases typed with
  | arrayRef read cell_type => exact .inl ⟨rfl, _, read, cell_type⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

/-- A memory array's elements each have its element type. -/
theorem arrayObject_inv
    {context : Context} {heap : Heap}
    {element : Ty} {elements : List Value} {type : Ty}
    (typed : ValueHasType context heap (.arrayObject element elements) type) :
    (type = Ty.arrayObject element ∧
      ValuesHaveTypes context heap elements (List.replicate elements.length element)) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.arrayObject element elements) inner) := by
  cases typed with
  | arrayObject elements_typed => exact .inl ⟨rfl, elements_typed⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

/-- A memref names a heap cell that holds a memory array's elements. -/
theorem memref_inv
    {context : Context} {heap : Heap}
    {element : Ty} {location : Location} {position : Nat} {type : Ty}
    (typed : ValueHasType context heap (.memref element location position) type) :
    (type = Ty.memref element ∧
      ∃ cell, Heap.Reads heap location cell ∧ cell.type = Ty.arrayObject element) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.memref element location position) inner) := by
  cases typed with
  | memref read cell_type => exact .inl ⟨rfl, _, read, cell_type⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

/-- A memref to an element of a memory array has the memref type of the array's
element type, as the array's reference names the same cell. -/
theorem memref_of_arrayRef
    {context : Context} {heap : Heap}
    {element arrayElement : Ty} {location : Location} {position : Nat}
    (typed : ValueHasType context heap (.arrayRef element location) (Ty.array arrayElement)) :
    ValueHasType context heap (.memref element location position) (Ty.memref arrayElement) := by
  rcases typed.arrayRef_inv with ⟨equal, cell, read, cell_type⟩ | ⟨_, equal, _⟩
  · have same : arrayElement = element := by
      simpa [Ty.array] using equal
    subst same
    exact .memref read cell_type
  · simp [Ty.array] at equal

/-- The memory array a memref names has the memref's element type. -/
theorem arrayRef_of_memref
    {context : Context} {heap : Heap}
    {element referenced : Ty} {location : Location} {position : Nat}
    (typed : ValueHasType context heap (.memref element location position) (Ty.memref referenced)) :
    ValueHasType context heap (.arrayRef element location) (Ty.array referenced) := by
  rcases typed.memref_inv with ⟨equal, cell, read, cell_type⟩ | ⟨_, equal, _⟩
  · have same : referenced = element := by
      simpa [Ty.memref] using equal
    subst same
    exact .arrayRef read cell_type
  · simp [Ty.memref] at equal

/-- A slice's base is a memory array or a slice. -/
theorem arraySlice_inv
    {context : Context} {heap : Heap}
    {base : Value} {start length : Nat} {type : Ty}
    (typed : ValueHasType context heap (.arraySlice base start length) type) :
    (∃ baseType, type = Ty.arraySlice baseType ∧
      ValueHasType context heap base baseType ∧ baseType.arraySliceBaseAllowed = true) ∨
    (∃ inner, type = .comptime inner ∧
      ValueHasType context heap (.arraySlice base start length) inner) := by
  cases typed with
  | arraySlice base_typed allowed => exact .inl ⟨_, rfl, base_typed, allowed⟩
  | comptime inner_typed => exact .inr ⟨_, rfl, inner_typed⟩

end ValueHasType

namespace Heap.CellsWrite

/-- Every cell in a written list is either the replacement or an old cell. -/
theorem member_updated
    {cells updated : List Cell} {index : Nat} {replacement selected : Cell}
    (write : CellsWrite cells index replacement updated)
    (member : selected ∈ updated) :
    selected = replacement ∨ selected ∈ cells := by
  induction write with
  | head =>
      simp only [List.mem_cons] at member ⊢
      rcases member with equal | old
      · exact .inl equal
      · exact .inr (.inr old)
  | tail write ih =>
      simp only [List.mem_cons] at member ⊢
      rcases member with head | tailMember
      · exact .inr (.inl head)
      · rcases ih tailMember with replacement | old
        · exact .inl replacement
        · exact .inr (.inr old)

end Heap.CellsWrite

/-- Changing only the EVM state keeps the heap well typed. -/
theorem HeapWellTyped.with_evm
    {context : Context} {heap : Heap}
    (heap_typed : HeapWellTyped context heap) (state : Solcore.Evm.State) :
    HeapWellTyped context { heap with evm := state } := by
  intro cell member
  exact (heap_typed cell member).mono (HeapMetadataExtend.with_evm heap state)

namespace HeapWellTyped

private theorem cellAt_mem
    {cells : List Cell} {index : Nat} {cell : Cell}
    (selected : Heap.CellAt cells index cell) : cell ∈ cells := by
  induction selected with
  | head => simp
  | tail _ induction => exact List.mem_cons_of_mem _ induction

private theorem read_mem
    {heap : Heap} {location : Location} {cell : Cell}
    (read : Heap.Reads heap location cell) : cell ∈ heap.cells := by
  cases read with
  | intro selected =>
      exact cellAt_mem selected

theorem transportContext
    {source target : Context} {heap : Heap}
    (supports : TypeContextSupports source target)
    (typed : HeapWellTyped source heap) :
    HeapWellTyped target heap := by
  intro cell member
  exact (typed cell member).transportContext supports

theorem transportClosed
    {source target : Context} {heap : Heap}
    (signatures : target.signatures = source.signatures)
    (sourceClosed : source.typeParameters = [])
    (targetClosed : target.typeParameters = [])
    (sourceVariablesClosed : source.typeVariables = [])
    (targetResidualVariablesOpen : target.residualTypeVariables = true)
    (typed : HeapWellTyped source heap) :
    HeapWellTyped target heap :=
  typed.transportContext
    (TypeContextSupports.ofClosed signatures sourceClosed targetClosed
      sourceVariablesClosed targetResidualVariablesOpen)

theorem iff_of_binderExtends
    {owner : Resolved.DeclarationId} {source target : Context}
    {binder : TypedBinder} {heap : Heap}
    (extension : BinderExtends owner source binder target) :
    HeapWellTyped source heap ↔ HeapWellTyped target heap := by
  constructor
  · exact transportContext
      (TypeContextSupports.ofBinderExtendsForward extension)
  · exact transportContext
      (TypeContextSupports.ofBinderExtendsBackward extension)

/-- A fresh allocation preserves deep heap typing. -/
theorem allocate
    {context : Context} {before after : Heap}
    {location : Location} {type : Ty} {value : Option Value}
    (heap_typed : HeapWellTyped context before)
    (value_typed : OptionalValueHasType context before value type)
    (allocation : Heap.Allocates before type value location after) :
    HeapWellTyped context after := by
  have extension := HeapTypesExtend.of_allocation allocation
  cases allocation
  intro cell member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with old | fresh
  · exact (heap_typed cell old).mono extension
  · subst cell
    exact ⟨value_typed.mono extension, .none type⟩

/-- Allocating a typed principal generalized closure preserves deep heap
typing.  The new cell has no ordinary value and retains the scheme body as its
principal type. -/
theorem allocateGeneralized
    {context : Context} {before after : Heap}
    {location : Location} {function : GeneralizedClosure}
    (heap_typed : HeapWellTyped context before)
    (function_typed : GeneralizedClosureWellTyped context before function)
    (allocation : Heap.AllocatesGeneralized before function location after) :
    HeapWellTyped context after := by
  have extension := HeapTypesExtend.of_generalized_allocation allocation
  cases allocation
  intro cell member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with old | fresh
  · exact (heap_typed cell old).mono extension
  · subst cell
    exact ⟨.none _, .some (function_typed.mono extension)⟩

/-- Replacing one cell by a value of its retained type preserves deep heap
typing. -/
theorem write
    {context : Context} {before after : Heap}
    {location : Location} {value : Option Value} {previous : Cell}
    (heap_typed : HeapWellTyped context before)
    (read : Heap.Reads before location previous)
    (value_typed : OptionalValueHasType context before value previous.type)
    (write : Heap.Writes before location value after) :
    HeapWellTyped context after := by
  have extension := HeapTypesExtend.of_write write
  cases write with
  | @intro writePrevious updatedCells writeRead cellsWrite =>
      have previous_eq : previous = writePrevious := read.functional writeRead
      have replacement_typed :
          OptionalValueHasType context before value writePrevious.type := by
        simpa [previous_eq] using value_typed
      intro cell member
      by_cases replacement : cell = { writePrevious with value := value }
      · subst cell
        exact ⟨replacement_typed.mono extension,
          (heap_typed writePrevious (read_mem writeRead)).generalized.mono
            extension⟩
      · rcases cellsWrite.member_updated member with same | oldMember
        · exact (replacement same).elim
        · exact (heap_typed cell oldMember).mono extension

/-- Allocating a typed source-ordered binding vector preserves the deep heap
invariant. -/
theorem bind
    {context : Context}
    {environment finalEnvironment : Environment}
    {before after : Heap} {bindings : List (TypedBinder × Value)}
    (heap_typed : HeapWellTyped context before)
    (bindings_typed : BindingValuesHaveTypes context before bindings)
    (bound : BindingsBind environment before bindings finalEnvironment after) :
    HeapWellTyped context after := by
  induction bound generalizing context with
  | nil => exact heap_typed
  | cons head tail induction =>
      cases bindings_typed with
      | cons value_typed remaining_typed =>
          cases head with
          | intro allocation =>
              have middle_typed := heap_typed.allocate
                (.some value_typed) allocation
              have extension := HeapTypesExtend.of_allocation allocation
              exact induction middle_typed (remaining_typed.mono extension)

/-- Allocating a copy of a typed cell preserves deep heap typing. -/
theorem allocateCopy
    {context : Context} {before after : Heap}
    {location copy : Location} {cell : Cell}
    (heap_typed : HeapWellTyped context before)
    (read : Heap.Reads before location cell)
    (allocation : Heap.AllocatesCopy before cell copy after) :
    HeapWellTyped context after := by
  have extension := HeapTypesExtend.of_copy allocation
  have cell_typed := heap_typed cell (read_mem read)
  cases allocation
  intro other member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with old | fresh
  · exact (heap_typed other old).mono extension
  · subst other
    exact cell_typed.mono extension

/-- Copying a captured environment keeps the heap deeply typed: each fresh
cell repeats a typed cell. -/
theorem copy
    {context : Context} {source : TypedSource} {environment copies : Environment}
    {before after : Heap}
    (heap_typed : HeapWellTyped context before)
    (copy : EnvironmentCopies source environment before copies after) :
    HeapWellTyped context after := by
  induction copy with
  | nil => exact heap_typed
  | shared _ _ ih => exact ih heap_typed
  | copied _ read allocate _ ih => exact ih (heap_typed.allocateCopy read allocate)

end HeapWellTyped

namespace EnvironmentCopies

/-- A copied environment agrees with the lexical scope of its original. -/
theorem agrees
    {scope : Resolved.LocalScope Scheme} {source : TypedSource}
    {environment copies : Environment} {before after : Heap}
    (agrees : EnvironmentAgrees before scope environment)
    (copy : EnvironmentCopies source environment before copies after) :
    EnvironmentAgrees after scope copies := by
  induction copy generalizing scope with
  | nil =>
      cases agrees
      exact .nil
  | shared _ tail ih =>
      cases agrees with
      | cons headRead cell_type storage rest =>
          exact .cons (tail.preserves_read headRead) cell_type storage (ih rest)
  | copied _ read allocate tail ih =>
      cases agrees with
      | cons headRead cell_type storage rest =>
          have same := read.functional headRead
          subst same
          exact .cons (tail.preserves_read allocate.reads_new) cell_type storage
            (ih (rest.mono (HeapTypesExtend.of_copy allocate)))

end EnvironmentCopies

end Solcore.SourceSemantics.Dynamic
end

section
-- leanmerge: from Solcore.SourceSemantics.Dynamic.Default
/-!
Declarative default values for the source runtime domain.

The rules cover exactly the source type forms for which execution can create a
default without choosing a nominal constructor or synthesizing code: the four
primitive types, the fixed-width integer types, products, proxies, mappings,
and staging wrappers.  The
relation is independent of the executable default-value function.
-/

set_option autoImplicit false

namespace Solcore.SourceSemantics.Dynamic

open TypeSystem

/-- Source types which have a canonical runtime default. -/
inductive Defaultable : Ty → Prop where
  | unit : Defaultable .unit
  | bool : Defaultable .bool
  | word : Defaultable .word
  | integer : Defaultable .integer
  | fixed (type : FixedInteger) : Defaultable (.fixed type)
  | product {left right : Ty}
      (left_defaultable : Defaultable left)
      (right_defaultable : Defaultable right) :
      Defaultable (.product left right)
  | proxy (inner : Ty) : Defaultable (.proxy inner)
  | mapping (keyType valueType : Ty) :
      Defaultable (.mapping keyType valueType)
  | comptime {inner : Ty} (inner_defaultable : Defaultable inner) :
      Defaultable (.comptime inner)

/-- Exact canonical default denoted by one defaultable source type. -/
inductive DefaultValue : Ty → Value → Prop where
  | unit : DefaultValue .unit .unit
  | bool : DefaultValue .bool (.bool false)
  | word : DefaultValue .word (.word Core.Word.zero)
  | integer : DefaultValue .integer (.integer 0)
  /-- A fixed-width integer defaults to zero, whose word is canonical. -/
  | fixed (type : FixedInteger) : DefaultValue (.fixed type) (.word Core.Word.zero)
  | product
      {leftType rightType : Ty} {left right : Value}
      (left_default : DefaultValue leftType left)
      (right_default : DefaultValue rightType right) :
      DefaultValue (.product leftType rightType) (.product left right)
  | proxy (inner : Ty) : DefaultValue (.proxy inner) (.proxy inner)
  | mapping (keyType valueType : Ty) :
      DefaultValue (.mapping keyType valueType)
        (.mapping keyType valueType [])
  | comptime
      {inner : Ty} {value : Value}
      (inner_default : DefaultValue inner value) :
      DefaultValue (.comptime inner) value

namespace DefaultValue

/-- Every canonical default has its indexing source type. -/
theorem hasType
    {context : Context} {heap : Heap} {type : Ty} {value : Value}
    (defaultValue : DefaultValue type value) :
    ValueHasType context heap value type := by
  induction defaultValue with
  | unit => exact .unit
  | bool => exact .bool false
  | word => exact .word Core.Word.zero
  | integer => exact .integer 0
  | fixed type => exact .fixed Core.Word.zero (FixedInteger.canonical_zero type)
  | product _ _ left_ih right_ih => exact .product left_ih right_ih
  | proxy inner => exact .proxy inner
  | mapping keyType valueType =>
      exact .mapping (.nil keyType valueType)
  | comptime _ inner_ih => exact .comptime inner_ih

/-- Default existence implies the structural defaultability classification. -/
theorem defaultable
    {type : Ty} {value : Value} (defaultValue : DefaultValue type value) :
    Defaultable type := by
  induction defaultValue with
  | unit => exact .unit
  | bool => exact .bool
  | word => exact .word
  | integer => exact .integer
  | fixed type => exact .fixed type
  | product _ _ left_ih right_ih => exact .product left_ih right_ih
  | proxy inner => exact .proxy inner
  | mapping keyType valueType => exact .mapping keyType valueType
  | comptime _ inner_ih => exact .comptime inner_ih

/-- The canonical default is unique. -/
theorem functional
    {type : Ty} {left right : Value}
    (leftDefault : DefaultValue type left)
    (rightDefault : DefaultValue type right) :
    left = right := by
  induction leftDefault generalizing right with
  | unit => cases rightDefault; rfl
  | bool => cases rightDefault; rfl
  | word => cases rightDefault; rfl
  | integer => cases rightDefault; rfl
  | fixed _ => cases rightDefault; rfl
  | product leftDefault rightDefault left_ih right_ih =>
      cases rightDefault with
      | product otherLeft otherRight =>
          rw [left_ih otherLeft, right_ih otherRight]
  | proxy inner => cases rightDefault; rfl
  | mapping keyType valueType => cases rightDefault; rfl
  | comptime innerDefault ih =>
      cases rightDefault with
      | comptime otherDefault => exact ih otherDefault

/-- Flexible variables do not acquire an arbitrary default. -/
theorem not_variable (metavariable : TypeVarId) (value : Value) :
    ¬ DefaultValue (.variable metavariable) value := by
  intro defaultValue
  cases defaultValue

/-- Rigid parameters do not acquire an arbitrary default. -/
theorem not_parameter (parameter : TypeParameterId) (value : Value) :
    ¬ DefaultValue (.parameter parameter) value := by
  intro defaultValue
  cases defaultValue

/-- Function values require code provenance and are never synthesized as
defaults. -/
theorem not_function (parameter result : Ty) (value : Value) :
    ¬ DefaultValue (.function parameter result) value := by
  intro defaultValue
  cases defaultValue

/-- Recovery types have no dynamic default. -/
theorem not_error (value : Value) : ¬ DefaultValue .error value := by
  intro defaultValue
  cases defaultValue

end DefaultValue

namespace Defaultable

/-- Every classified type has a canonical value. -/
theorem exists_default {type : Ty} (defaultable : Defaultable type) :
    ∃ value, DefaultValue type value := by
  induction defaultable with
  | unit => exact ⟨.unit, .unit⟩
  | bool => exact ⟨.bool false, .bool⟩
  | word => exact ⟨.word Core.Word.zero, .word⟩
  | integer => exact ⟨.integer 0, .integer⟩
  | fixed type => exact ⟨.word Core.Word.zero, .fixed type⟩
  | product _ _ left_ih right_ih =>
      rcases left_ih with ⟨left, leftDefault⟩
      rcases right_ih with ⟨right, rightDefault⟩
      exact ⟨.product left right, .product leftDefault rightDefault⟩
  | proxy inner => exact ⟨.proxy inner, .proxy inner⟩
  | mapping keyType valueType =>
      exact ⟨.mapping keyType valueType [], .mapping keyType valueType⟩
  | comptime _ inner_ih =>
      rcases inner_ih with ⟨value, defaultValue⟩
      exact ⟨value, .comptime defaultValue⟩

end Defaultable

theorem defaultValue_exists_iff (type : Ty) :
    (∃ value, DefaultValue type value) ↔ Defaultable type := by
  constructor
  · rintro ⟨value, defaultValue⟩
    exact defaultValue.defaultable
  · intro defaultable
    exact defaultable.exists_default

end Solcore.SourceSemantics.Dynamic
end
