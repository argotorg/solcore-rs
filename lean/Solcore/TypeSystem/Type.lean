import Solcore.Resolved.Identity

/-!
# Source types

`TypeSystem.Ty` is the source type language, in front of the concrete `Core.Ty`. It separates
flexible inference variables from rigid generic parameters.
-/

/-! A small source-level type language.

`Core.Ty` remains the concrete runtime type language.  This language lives in
front of it and distinguishes flexible inference variables from rigid source
generic parameters. -/

set_option autoImplicit false

namespace Solcore.TypeSystem

/-- A flexible metavariable allocated by type inference. -/
structure TypeVarId where
  index : Nat
  deriving Repr, DecidableEq

/-- A rigid generic parameter owned by one resolved declaration. -/
structure TypeParameterId where
  owner : Resolved.DeclarationId
  index : Nat
  deriving Repr, DecidableEq

/-- The width of a fixed-width integer type, in bits. -/
inductive IntegerWidth where
  | w8
  | w16
  | w32
  | w64
  | w128
  | w256
  deriving Repr, DecidableEq

namespace IntegerWidth

def bits : IntegerWidth → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128
  | .w256 => 256

def all : List IntegerWidth := [.w8, .w16, .w32, .w64, .w128, .w256]

theorem bits_le (width : IntegerWidth) : width.bits ≤ 256 := by
  cases width <;> decide

end IntegerWidth

/-- One of the Rust compiler's twelve fixed-width integer types, `uintN` when
`signed` is false and `intN` otherwise. An unsigned value is its own canonical
word. A signed value is in two's complement, sign-extended from bit `N - 1`. -/
structure FixedInteger where
  signed : Bool
  width : IntegerWidth
  deriving Repr, DecidableEq

namespace FixedInteger

/-- The type's name in source programs, such as `uint8` or `int256`. -/
def name (type : FixedInteger) : String :=
  (if type.signed then "int" else "uint") ++ toString type.width.bits

/-- The least value of the type. -/
def min (type : FixedInteger) : Int :=
  if type.signed then -(2 ^ (type.width.bits - 1) : Nat) else 0

/-- The greatest value of the type. -/
def max (type : FixedInteger) : Int :=
  if type.signed then (2 ^ (type.width.bits - 1) - 1 : Nat) else (2 ^ type.width.bits - 1 : Nat)

/-- Whether the word whose value is `n` (below `2^256`) represents a value of
the type: below `2^N` for `uintN`, and sign-extended from bit `N - 1` for
`intN`. -/
def canonical (type : FixedInteger) (n : Nat) : Bool :=
  if type.signed then
    n < 2 ^ (type.width.bits - 1) || 2 ^ 256 - 2 ^ (type.width.bits - 1) ≤ n
  else n < 2 ^ type.width.bits

/-- Zero is canonical for every fixed-width integer type. -/
theorem canonical_zero (type : FixedInteger) : type.canonical 0 = true := by
  unfold canonical
  split <;> simp [Nat.two_pow_pos]

/-- The greatest value of the type, which bounds a literal: `2^N - 1` for `uintN`
and `2^(N-1) - 1` for `intN`. -/
def maxNat (type : FixedInteger) : Nat :=
  if type.signed then 2 ^ (type.width.bits - 1) - 1 else 2 ^ type.width.bits - 1

/-- The greatest magnitude of a negative value of the type, which bounds a
negative literal: `2^(N-1)` for `intN` and 0 for `uintN`. -/
def minMagnitude (type : FixedInteger) : Nat :=
  if type.signed then 2 ^ (type.width.bits - 1) else 0

theorem maxNat_lt (type : FixedInteger) : type.maxNat < 2 ^ 256 := by
  have bits := type.width.bits_le
  have full : 2 ^ type.width.bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) bits
  have half : 2 ^ (type.width.bits - 1) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have fullPositive := Nat.two_pow_pos type.width.bits
  have halfPositive := Nat.two_pow_pos (type.width.bits - 1)
  unfold maxNat
  split <;> omega

/-- A literal no greater than the type's greatest value is canonical. -/
theorem canonical_of_le_maxNat {type : FixedInteger} {n : Nat} (bounded : n ≤ type.maxNat) :
    type.canonical n = true := by
  have fullPositive := Nat.two_pow_pos type.width.bits
  have halfPositive := Nat.two_pow_pos (type.width.bits - 1)
  unfold maxNat at bounded
  unfold canonical
  split
  · rename_i signed
    rw [ite_eq_left signed] at bounded
    have below : n < 2 ^ (type.width.bits - 1) := by omega
    simp [below]
  · rename_i unsigned
    rw [ite_eq_right unsigned] at bounded
    have below : n < 2 ^ type.width.bits := by omega
    simp [below]

/-- `uint256`, the type an open literal defaults to. -/
def uint256 : FixedInteger := ⟨false, .w256⟩

/-- The twelve types, unsigned first. -/
def all : List FixedInteger :=
  IntegerWidth.all.map (⟨false, ·⟩) ++ IntegerWidth.all.map (⟨true, ·⟩)

/-- The type a source name denotes, if it is one of the twelve. -/
def ofName? (name : String) : Option FixedInteger :=
  all.find? (·.name = name)

end FixedInteger

/-- Built-ins which do not need declaration identities in the first slice. -/
inductive BuiltinType where
  | unit
  | bool
  | word
  | integer
  | string
  /-- `uint8` … `uint256` and `int8` … `int256`. -/
  | fixed (type : FixedInteger)
  /-- `T[]`, a memory array, applied to its element type. -/
  | memoryArray
  /-- The type of the source semantics' heap cell that holds a memory array's
  elements, applied to the element type. No source type names it. -/
  | arrayObject
  /-- `arraySlice<B>`, a read-only view of a memory array or of a slice,
  applied to its base's type. -/
  | arraySlice
  /-- `memref<T>`, a checked reference to one element of a memory array,
  applied to the element's type. -/
  | memref
  deriving Repr, DecidableEq

/-- The stable identity at the head of a type application. -/
inductive TypeConstructorId where
  | builtin (type : BuiltinType)
  | declaration (id : Resolved.DeclarationId)
  deriving Repr, DecidableEq

/--
Semantic source types.  `variable` is flexible; `parameter` is rigid.
Nominal arguments are represented by left-associated `application` nodes.
-/
inductive Ty where
  | variable (id : TypeVarId)
  | parameter (id : TypeParameterId)
  | constructor (id : TypeConstructorId)
  | application (function argument : Ty)
  | function (parameter result : Ty)
  | product (left right : Ty)
  | mapping (key value : Ty)
  | proxy (inner : Ty)
  | comptime (inner : Ty)
  | error
  deriving Repr, DecidableEq

/-- Syntactic occurrence of one rigid declaration parameter in a type.
This low-level predicate is independent of substitution lookup and can be
shared by frontend collectors and declarative source semantics. -/
def TypeParameterOccurs (parameter : TypeParameterId) : Ty → Prop
  | .parameter candidate => candidate = parameter
  | .application function argument
  | .function function argument
  | .product function argument
  | .mapping function argument =>
      TypeParameterOccurs parameter function ∨
        TypeParameterOccurs parameter argument
  | .proxy inner
  | .comptime inner => TypeParameterOccurs parameter inner
  | .variable _
  | .constructor _
  | .error => False

namespace Ty

def unit : Ty := .constructor (.builtin .unit)

def bool : Ty := .constructor (.builtin .bool)

def word : Ty := .constructor (.builtin .word)

/-- The arbitrary-precision source integer type.  It is staged and therefore
does not by itself acquire a `Core.Ty` projection. -/
def integer : Ty := .constructor (.builtin .integer)

/-- A source string is a finite sequence of bytes. -/
def string : Ty := .constructor (.builtin .string)

/-- One of the twelve fixed-width integer types. Its runtime type is `word`. -/
def fixed (type : FixedInteger) : Ty := .constructor (.builtin (.fixed type))

/-- The carriers of an integer literal: `word`, `integer` and the twelve
fixed-width integer types. -/
def IntegerLiteralCarrier (type : Ty) : Prop :=
  type = .word ∨ type = .integer ∨ ∃ fixed, type = .fixed fixed

/-- The numeric-pattern carriers: `word`, `integer` and `uint256`, the type an
open numeric pattern defaults to. -/
def IntegerPatternCarrier (type : Ty) : Prop :=
  type = .word ∨ type = .integer ∨ type = .fixed .uint256

/-- The fixed-width integer type a type is, if it is one of the twelve. -/
def fixedInteger? : Ty → Option FixedInteger
  | .constructor (.builtin (.fixed type)) => some type
  | _ => none

/-- `T[]`, a memory array of `element`. -/
def array (element : Ty) : Ty := .application (.constructor (.builtin .memoryArray)) element

/-- The type of the heap cell that holds the elements of a memory array of
`element` in the source semantics. -/
def arrayObject (element : Ty) : Ty :=
  .application (.constructor (.builtin .arrayObject)) element

/-- The element type of a memory array type. -/
def arrayElement? : Ty → Option Ty
  | .application (.constructor (.builtin .memoryArray)) element => some element
  | _ => none

/-- A type whose array element is `element` is the memory array of it. -/
theorem arrayElement?_eq_some {type element : Ty} (found : type.arrayElement? = some element) :
    type = array element := by
  unfold arrayElement? at found
  split at found
  · cases found
    rfl
  · cases found

/-- `arraySlice<B>`, a read-only view of a memory array or of a slice whose
type is `base`. -/
def arraySlice (base : Ty) : Ty := .application (.constructor (.builtin .arraySlice)) base

/-- The base type of a slice type. -/
def arraySliceBase? : Ty → Option Ty
  | .application (.constructor (.builtin .arraySlice)) base => some base
  | _ => none

/-- A type whose slice base is `base` is the slice of it. -/
theorem arraySliceBase?_eq_some {type base : Ty} (found : type.arraySliceBase? = some base) :
    type = arraySlice base := by
  unfold arraySliceBase? at found
  split at found
  · cases found
    rfl
  · cases found

/-- `memref<T>`, a checked reference to one element of type `element` of a
memory array, as std's `memref(p + 32 + 32·i)`. -/
def memref (element : Ty) : Ty := .application (.constructor (.builtin .memref)) element

/-- The element type of a memref type. -/
def memrefElement? : Ty → Option Ty
  | .application (.constructor (.builtin .memref)) element => some element
  | _ => none

/-- A type whose memref element is `element` is the memref of it. -/
theorem memrefElement?_eq_some {type element : Ty} (found : type.memrefElement? = some element) :
    type = memref element := by
  unfold memrefElement? at found
  split at found
  · cases found
    rfl
  · cases found

/-- Whether a slice may view `base`. Lean supports two bases with `Length`
and `RValueIdxAccess` in std, a memory array and a slice. -/
def arraySliceBaseAllowed : Ty → Bool
  | .application (.constructor (.builtin .memoryArray)) _
  | .application (.constructor (.builtin .arraySlice)) _ => true
  | _ => false

/-- Whether a memory array may hold `element`. Of the types with
`Typedef<word>` in std, Lean allows `word`, the twelve integer types and
memory arrays. -/
def arrayElementAllowed : Ty → Bool
  | .constructor (.builtin .word)
  | .constructor (.builtin (.fixed _))
  | .application (.constructor (.builtin .memoryArray)) _ => true
  | _ => false

/-- Whether a memory array, a slice of one or a memref into one occurs anywhere in
a type. -/
def containsArray : Ty → Bool
  | .application (.constructor (.builtin .memoryArray)) _ => true
  | .application (.constructor (.builtin .arraySlice)) _ => true
  | .application (.constructor (.builtin .memref)) _ => true
  | .application leftPart rightPart
  | .function leftPart rightPart
  | .product leftPart rightPart
  | .mapping leftPart rightPart => leftPart.containsArray || rightPart.containsArray
  | .proxy inner
  | .comptime inner => inner.containsArray
  | .variable _
  | .parameter _
  | .constructor _
  | .error => false

/-- Every memory array in a type holds an element `arrayElementAllowed`
admits, every slice views a memory array or a slice, every memref refers to an
element `arrayElementAllowed` admits, and no mapping holds any of them.
The Rust compiler treats mappings as storage. -/
def arraysWellFormed : Ty → Bool
  | .application (.constructor (.builtin .memoryArray)) element =>
      element.arrayElementAllowed && element.arraysWellFormed
  | .application (.constructor (.builtin .arraySlice)) base =>
      base.arraySliceBaseAllowed && base.arraysWellFormed
  | .application (.constructor (.builtin .memref)) element =>
      element.arrayElementAllowed && element.arraysWellFormed
  | .mapping key value =>
      !key.containsArray && !value.containsArray &&
        key.arraysWellFormed && value.arraysWellFormed
  | .application leftPart rightPart
  | .function leftPart rightPart
  | .product leftPart rightPart => leftPart.arraysWellFormed && rightPart.arraysWellFormed
  | .proxy inner
  | .comptime inner => inner.arraysWellFormed
  | .variable _
  | .parameter _
  | .constructor _
  | .error => true

/-- Left-associated type application. -/
def applyMany (head : Ty) (arguments : List Ty) : Ty :=
  arguments.foldl Ty.application head

/-- A nominal declaration applied to zero or more type arguments. -/
def nominal (declaration : Resolved.DeclarationId) (arguments : List Ty := []) : Ty :=
  applyMany (.constructor (.declaration declaration)) arguments

/-- Right-associated products, with the conventional zero/singleton cases. -/
def productMany : List Ty → Ty
  | [] => unit
  | [type] => type
  | type :: types => .product type (productMany types)

private def insertVariable (variables : List TypeVarId) (metavariable : TypeVarId) :
    List TypeVarId :=
  if metavariable ∈ variables then variables else variables ++ [metavariable]

private def unionVariables (left right : List TypeVarId) : List TypeVarId :=
  right.foldl insertVariable left

/-- Flexible variables occurring in a type, in stable left-to-right order. -/
def freeVariables : Ty → List TypeVarId
  | .variable metavariable => [metavariable]
  | .parameter _
  | .constructor _
  | .error => []
  | .application leftPart rightPart
  | .function leftPart rightPart
  | .product leftPart rightPart
  | .mapping leftPart rightPart =>
      unionVariables leftPart.freeVariables rightPart.freeVariables
  | .proxy inner
  | .comptime inner => inner.freeVariables

private theorem insertVariable_nodup
    {variables : List TypeVarId} (metavariable : TypeVarId)
    (nodup : variables.Nodup) :
    (insertVariable variables metavariable).Nodup := by
  unfold insertVariable
  by_cases present : metavariable ∈ variables
  · rw [ite_eq_left present]
    exact nodup
  · rw [ite_eq_right present, List.nodup_append]
    refine ⟨nodup, by simp, ?_⟩
    intro candidate member
    simp only [List.mem_singleton]
    intro other other_eq same
    subst other
    exact present (same ▸ member)

private theorem unionVariables_nodup
    (right : List TypeVarId) {left : List TypeVarId}
    (nodup : left.Nodup) :
    (unionVariables left right).Nodup := by
  unfold unionVariables
  induction right generalizing left with
  | nil => exact nodup
  | cons head tail induction =>
      exact induction (insertVariable_nodup head nodup)

/-- The stable flexible-variable ledger of every source type contains each
metavariable at most once. -/
theorem freeVariables_nodup (type : Ty) : type.freeVariables.Nodup := by
  induction type with
  | «variable» | «parameter» | constructor | error => simp [freeVariables]
  | application left right leftInduction _
  | function left right leftInduction _
  | product left right leftInduction _
  | mapping left right leftInduction _ =>
      exact unionVariables_nodup right.freeVariables leftInduction
  | proxy inner induction
  | comptime inner induction => exact induction

/-- Every flexible variable in a type lies below the allocator bound. -/
def VariablesBelow (next : Nat) (type : Ty) : Prop :=
  ∀ metavariable, metavariable ∈ type.freeVariables →
    metavariable.index < next

/-- A type remains allocator-bounded when the bound grows. -/
theorem VariablesBelow.weaken
    {type : Ty} {lower upper : Nat}
    (below : VariablesBelow lower type) (bound : lower ≤ upper) :
    VariablesBelow upper type := by
  intro metavariable member
  exact Nat.lt_of_lt_of_le (below metavariable member) bound

private theorem mem_unionVariables_iff (metavariable : TypeVarId)
    (left right : List TypeVarId) :
    metavariable ∈ unionVariables left right ↔
      metavariable ∈ left ∨ metavariable ∈ right := by
  induction right generalizing left with
  | nil => simp [unionVariables]
  | cons head tail induction =>
      change metavariable ∈ unionVariables
          (if head ∈ left then left else left ++ [head]) tail ↔
        metavariable ∈ left ∨ metavariable ∈ head :: tail
      rw [induction]
      by_cases present : head ∈ left
      · simp only [ite_eq_left present, List.mem_cons]
        constructor
        · rintro (member | member)
          · exact Or.inl member
          · exact Or.inr (Or.inr member)
        · rintro (member | same | member)
          · exact Or.inl member
          · exact Or.inl (by simpa [same] using present)
          · exact Or.inr member
      · simp [present, or_assoc]

@[simp] theorem mem_freeVariables_application_iff
    (metavariable : TypeVarId) (function argument : Ty) :
    metavariable ∈ (Ty.application function argument).freeVariables ↔
      metavariable ∈ function.freeVariables ∨
        metavariable ∈ argument.freeVariables := by
  exact mem_unionVariables_iff metavariable _ _

@[simp] theorem mem_freeVariables_array_iff
    (metavariable : TypeVarId) (element : Ty) :
    metavariable ∈ (Ty.array element).freeVariables ↔
      metavariable ∈ element.freeVariables := by
  rw [array, mem_freeVariables_application_iff]
  simp [freeVariables]

@[simp] theorem mem_freeVariables_arraySlice_iff
    (metavariable : TypeVarId) (base : Ty) :
    metavariable ∈ (Ty.arraySlice base).freeVariables ↔
      metavariable ∈ base.freeVariables := by
  rw [arraySlice, mem_freeVariables_application_iff]
  simp [freeVariables]

@[simp] theorem mem_freeVariables_memref_iff
    (metavariable : TypeVarId) (element : Ty) :
    metavariable ∈ (Ty.memref element).freeVariables ↔
      metavariable ∈ element.freeVariables := by
  rw [memref, mem_freeVariables_application_iff]
  simp [freeVariables]

/-- The element type of a memory array, or of a slice's base: what a read
through the view gives. -/
def viewElement? : Ty → Option Ty
  | .application head argument =>
      match head with
      | .constructor (.builtin .memoryArray) => some argument
      | .constructor (.builtin .arraySlice) => argument.viewElement?
      | _ => none
  | _ => none

/-- Every variable of a view's element type is a variable of the view's type. -/
theorem mem_freeVariables_of_viewElement? {metavariable : TypeVarId} :
    ∀ {type element : Ty}, type.viewElement? = some element →
      metavariable ∈ element.freeVariables → metavariable ∈ type.freeVariables := by
  intro type
  induction type with
  | application head argument _ argumentIH =>
      intro element found member
      rw [mem_freeVariables_application_iff]
      cases head with
      | constructor constructor =>
          cases constructor with
          | builtin builtin =>
              cases builtin <;> simp only [viewElement?, reduceCtorEq] at found
              · cases found
                exact .inr member
              · exact .inr (argumentIH found member)
          | declaration _ => simp [viewElement?] at found
      | _ => simp [viewElement?] at found
  | _ => intro element found; simp [viewElement?] at found

/-- A view's element type is below every bound its type is. -/
theorem variablesBelow_of_viewElement? {next : Nat} {type element : Ty}
    (found : type.viewElement? = some element) (below : type.VariablesBelow next) :
    element.VariablesBelow next :=
  fun metavariable member => below metavariable (mem_freeVariables_of_viewElement? found member)

@[simp] theorem mem_freeVariables_function_iff
    (metavariable : TypeVarId) (parameter result : Ty) :
    metavariable ∈ (Ty.function parameter result).freeVariables ↔
      metavariable ∈ parameter.freeVariables ∨
        metavariable ∈ result.freeVariables := by
  exact mem_unionVariables_iff metavariable _ _

@[simp] theorem mem_freeVariables_product_iff
    (metavariable : TypeVarId) (left right : Ty) :
    metavariable ∈ (Ty.product left right).freeVariables ↔
      metavariable ∈ left.freeVariables ∨
        metavariable ∈ right.freeVariables := by
  exact mem_unionVariables_iff metavariable _ _

@[simp] theorem mem_freeVariables_mapping_iff
    (metavariable : TypeVarId) (key value : Ty) :
    metavariable ∈ (Ty.mapping key value).freeVariables ↔
      metavariable ∈ key.freeVariables ∨
        metavariable ∈ value.freeVariables := by
  exact mem_unionVariables_iff metavariable _ _

@[simp] theorem variablesBelow_variable_iff
    (next : Nat) (metavariable : TypeVarId) :
    VariablesBelow next (.variable metavariable) ↔
      metavariable.index < next := by
  simp [VariablesBelow, freeVariables]

@[simp] theorem variablesBelow_parameter
    (next : Nat) (parameter : TypeParameterId) :
    VariablesBelow next (.parameter parameter) := by
  simp [VariablesBelow, freeVariables]

@[simp] theorem variablesBelow_constructor
    (next : Nat) (constructor : TypeConstructorId) :
    VariablesBelow next (.constructor constructor) := by
  simp [VariablesBelow, freeVariables]

@[simp] theorem variablesBelow_application_iff
    (next : Nat) (function argument : Ty) :
    VariablesBelow next (.application function argument) ↔
      VariablesBelow next function ∧ VariablesBelow next argument := by
  constructor
  · intro below
    constructor
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_application_iff metavariable function argument).mpr
          (Or.inl member))
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_application_iff metavariable function argument).mpr
          (Or.inr member))
  · rintro ⟨functionBelow, argumentBelow⟩ metavariable member
    rw [mem_freeVariables_application_iff] at member
    exact member.elim (functionBelow metavariable) (argumentBelow metavariable)

@[simp] theorem variablesBelow_function_iff
    (next : Nat) (parameter result : Ty) :
    VariablesBelow next (.function parameter result) ↔
      VariablesBelow next parameter ∧ VariablesBelow next result := by
  constructor
  · intro below
    constructor
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_function_iff metavariable parameter result).mpr
          (Or.inl member))
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_function_iff metavariable parameter result).mpr
          (Or.inr member))
  · rintro ⟨parameterBelow, resultBelow⟩ metavariable member
    rw [mem_freeVariables_function_iff] at member
    exact member.elim (parameterBelow metavariable) (resultBelow metavariable)

@[simp] theorem variablesBelow_product_iff
    (next : Nat) (left right : Ty) :
    VariablesBelow next (.product left right) ↔
      VariablesBelow next left ∧ VariablesBelow next right := by
  constructor
  · intro below
    constructor
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_product_iff metavariable left right).mpr
          (Or.inl member))
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_product_iff metavariable left right).mpr
          (Or.inr member))
  · rintro ⟨leftBelow, rightBelow⟩ metavariable member
    rw [mem_freeVariables_product_iff] at member
    exact member.elim (leftBelow metavariable) (rightBelow metavariable)

@[simp] theorem variablesBelow_mapping_iff
    (next : Nat) (key value : Ty) :
    VariablesBelow next (.mapping key value) ↔
      VariablesBelow next key ∧ VariablesBelow next value := by
  constructor
  · intro below
    constructor
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_mapping_iff metavariable key value).mpr
          (Or.inl member))
    · intro metavariable member
      exact below metavariable
        ((mem_freeVariables_mapping_iff metavariable key value).mpr
          (Or.inr member))
  · rintro ⟨keyBelow, valueBelow⟩ metavariable member
    rw [mem_freeVariables_mapping_iff] at member
    exact member.elim (keyBelow metavariable) (valueBelow metavariable)

@[simp] theorem variablesBelow_proxy_iff (next : Nat) (inner : Ty) :
    VariablesBelow next (.proxy inner) ↔ VariablesBelow next inner := by
  rfl

@[simp] theorem variablesBelow_comptime_iff (next : Nat) (inner : Ty) :
    VariablesBelow next (.comptime inner) ↔ VariablesBelow next inner := by
  rfl

@[simp] theorem variablesBelow_error (next : Nat) :
    VariablesBelow next .error := by
  simp [VariablesBelow, freeVariables]

/-- Applying a type head to an argument row is allocator-bounded exactly
when the head and every argument are allocator-bounded. -/
@[simp] theorem variablesBelow_applyMany_iff
    (next : Nat) (head : Ty) (arguments : List Ty) :
    VariablesBelow next (applyMany head arguments) ↔
      VariablesBelow next head ∧
        ∀ argument ∈ arguments, VariablesBelow next argument := by
  induction arguments generalizing head with
  | nil => simp [applyMany]
  | cons argument arguments induction =>
      change VariablesBelow next
          (applyMany (.application head argument) arguments) ↔ _
      rw [induction, variablesBelow_application_iff,
        List.forall_mem_cons]
      constructor
      · rintro ⟨⟨headBelow, argumentBelow⟩, argumentsBelow⟩
        exact ⟨headBelow, argumentBelow, argumentsBelow⟩
      · rintro ⟨headBelow, argumentBelow, argumentsBelow⟩
        exact ⟨⟨headBelow, argumentBelow⟩, argumentsBelow⟩

/-- Allocator bounds compose through left-associated type application. -/
theorem variablesBelow_applyMany
    {next : Nat} {head : Ty} {arguments : List Ty}
    (headBelow : VariablesBelow next head)
    (argumentsBelow :
      ∀ argument ∈ arguments, VariablesBelow next argument) :
    VariablesBelow next (applyMany head arguments) := by
  exact (variablesBelow_applyMany_iff next head arguments).mpr
    ⟨headBelow, argumentsBelow⟩

/-- A right-associated product row is allocator-bounded when every element
is allocator-bounded. -/
theorem variablesBelow_productMany
    {next : Nat} {types : List Ty}
    (typesBelow : ∀ type ∈ types, VariablesBelow next type) :
    VariablesBelow next (productMany types) := by
  induction types with
  | nil => exact variablesBelow_constructor next (.builtin .unit)
  | cons head tail induction =>
      cases tail with
      | nil => exact typesBelow head (by simp)
      | cons second rest =>
          exact (variablesBelow_product_iff next head
            (productMany (second :: rest))).mpr
              ⟨typesBelow head (by simp), induction (by
                intro type member
                exact typesBelow type (by simp [member]))⟩

/-- Right-associated products of equally many types are equal only when their
types are. -/
theorem productMany_inj {left right : List Ty} (length : left.length = right.length)
    (same : productMany left = productMany right) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons _ _ => simp at length
  | cons first rest induction =>
      cases right with
      | nil => simp at length
      | cons second rest' =>
          cases rest with
          | nil =>
              cases rest' with
              | nil =>
                  change first = second at same
                  rw [same]
              | cons _ _ => simp at length
          | cons next tail =>
              cases rest' with
              | nil => simp at length
              | cons next' tail' =>
                  change Ty.product first (productMany (next :: tail)) =
                    Ty.product second (productMany (next' :: tail')) at same
                  injection same with headEq tailEq
                  rw [headEq, induction (right := next' :: tail') (by simpa using length) tailEq]

/-- A nominal type application is allocator-bounded when all of its type
arguments are allocator-bounded. -/
theorem variablesBelow_nominal
    {next : Nat} {declaration : Resolved.DeclarationId}
    {arguments : List Ty}
    (argumentsBelow :
      ∀ argument ∈ arguments, VariablesBelow next argument) :
    VariablesBelow next (nominal declaration arguments) := by
  simpa only [nominal] using variablesBelow_applyMany
    (variablesBelow_constructor next (.declaration declaration))
    argumentsBelow

/-- Whether a flexible metavariable occurs in a type. -/
def containsVariable (type : Ty) (metavariable : TypeVarId) : Bool :=
  type.freeVariables.contains metavariable

@[simp] theorem containsVariable_eq_false_iff
    (type : Ty) (metavariable : TypeVarId) :
    type.containsVariable metavariable = false ↔
      metavariable ∉ type.freeVariables := by
  simp [containsVariable]

/-- A fresh-variable lower bound strictly above every flexible variable. -/
def nextVariable (type : Ty) : Nat :=
  type.freeVariables.foldl (fun next metavariable => max next (metavariable.index + 1)) 0

private theorem foldl_nextVariable_mono
    (variables : List TypeVarId) (initial : Nat) :
    initial ≤ variables.foldl
      (fun next metavariable => max next (metavariable.index + 1)) initial := by
  induction variables generalizing initial with
  | nil => exact Nat.le_refl initial
  | cons metavariable variables induction =>
      exact Nat.le_trans (Nat.le_max_left initial (metavariable.index + 1))
        (induction (max initial (metavariable.index + 1)))

private theorem mem_index_lt_foldl_nextVariable
    (variables : List TypeVarId) (initial : Nat) {metavariable : TypeVarId}
    (member : metavariable ∈ variables) :
    metavariable.index < variables.foldl
      (fun next candidate => max next (candidate.index + 1)) initial := by
  induction variables generalizing initial with
  | nil => simp at member
  | cons head variables induction =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp member with same | member
      · subst head
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self metavariable.index)
          (foldl_nextVariable_mono variables
            (max initial (metavariable.index + 1)) |>
              Nat.le_trans (Nat.le_max_right initial
                (metavariable.index + 1)))
      · exact induction (max initial (head.index + 1)) member

/-- `nextVariable` is strictly above every flexible variable in the type. -/
theorem variablesBelow_nextVariable (type : Ty) :
    type.VariablesBelow type.nextVariable := by
  intro metavariable member
  exact mem_index_lt_foldl_nextVariable type.freeVariables 0 member

/-- Constructor-node size, used to choose a conservative unification budget. -/
def size : Ty → Nat
  | .variable _
  | .parameter _
  | .constructor _
  | .error => 1
  | .application left right
  | .function left right
  | .product left right
  | .mapping left right => left.size + right.size + 1
  | .proxy inner
  | .comptime inner => inner.size + 1

end Ty

end Solcore.TypeSystem
