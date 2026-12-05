import Solcore.Prove.Load.Basic

/-!
# Loading SAIL documents: lookups in a loaded program

The semantics finds a node, a ledger row and a catalog entry by comparing identities, and an
identity holds a module's name: comparing two by evaluation costs the kernel milliseconds.
A loaded program is numbered so that a lookup is a position instead:

* `Numbered`: node `k` of a body has occurrence `k` and row `k` of its ledger has
  requirement `k`. `Numbered.lookupExpression?`, `Numbered.lookupStatement?` and
  `Numbered.findRequirement` turn `list[k]? = some x` into the lookup's result.
* `Sorted`: a catalog list's identities are of one module, at increasing indices.
  `Sorted.find?` does the same for a catalog list.
* `Program.extend` puts a library's definitions after the ones of the library under it, and
  `Program.Extends` is what relates the two: each list of the base is a prefix.
* `Apart`: a list holds no identity of a module, as the lists of the libraries under the
  module's library do. A search by an identity of the module passes over such a list
  (`Apart.find?_append`), so a library's own entry is found at its position in the program
  that has the libraries under it first (`ProgramSorted.function?_extend` and the like), and
  no identity occurs twice in that program (`ProgramDistinct`).
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics

/-! ## Lists -/

/-- In a list whose keys all differ, the first element with the key of the element at a
position is that element. -/
theorem find?_key_of_getElem? {α β : Type} [DecidableEq β] {key : α → β} :
    ∀ {list : List α}, (list.map key).Nodup → ∀ {index : Nat} {element : α},
      list[index]? = some element →
      list.find? (fun candidate => decide (key candidate = key element)) = some element
  | [], _, _, _, at_index => by simp at at_index
  | head :: tail, nodup, 0, element, at_index => by
      have head_eq : head = element := by simpa using at_index
      simp [head_eq]
  | head :: tail, nodup, index + 1, element, at_index => by
      have at_tail : tail[index]? = some element := by simpa using at_index
      have nodup' : key head ∉ tail.map key ∧ (tail.map key).Nodup := by
        simpa [List.nodup_cons] using nodup
      have differs : key head ≠ key element := fun equal =>
        nodup'.1 (equal ▸ List.mem_map_of_mem (List.mem_of_getElem? at_tail))
      simp only [List.find?_cons, differs, decide_false]
      exact find?_key_of_getElem? nodup'.2 at_tail

/-- The positions of a list under an injective function all differ. -/
theorem nodup_range_map {β : Type} (make : Nat → β)
    (injective : ∀ left right, make left = make right → left = right) (count : Nat) :
    ((List.range count).map make).Nodup :=
  List.Pairwise.map make (fun _ _ differ equal => differ (injective _ _ equal))
    List.nodup_range

/-- An element of a list whose keys are its positions under `make` has the key of its
position. -/
theorem key_of_positions {α β : Type} {key : α → β} {make : Nat → β} {list : List α}
    (keys : list.map key = (List.range list.length).map make) {index : Nat} {element : α}
    (at_index : list[index]? = some element) : key element = make index := by
  have bound : index < list.length := (List.getElem?_eq_some_iff.mp at_index).1
  have mapped : (list.map key)[index]? = some (key element) := by simp [at_index]
  rw [keys] at mapped
  simpa [bound] using mapped.symm

/-- In a list whose keys are its positions under an injective `make`, the first element with
the key of a position is the element there. -/
theorem find?_of_positions {α β : Type} [DecidableEq β] {key : α → β} {make : Nat → β}
    {list : List α} (keys : list.map key = (List.range list.length).map make)
    (injective : ∀ left right, make left = make right → left = right)
    {index : Nat} {element : α} (at_index : list[index]? = some element) :
    list.find? (fun candidate => decide (key candidate = make index)) = some element := by
  rw [← key_of_positions keys at_index]
  exact find?_key_of_getElem? (keys ▸ nodup_range_map make injective list.length) at_index

/-- What a list finds, a list it is a prefix of finds. -/
theorem find?_of_prefix {α : Type} {predicate : α → Bool} {base list : List α} {element : α}
    (is_prefix : base <+: list) (found : base.find? predicate = some element) :
    list.find? predicate = some element := by
  obtain ⟨rest, rfl⟩ := is_prefix
  simp [List.find?_append, found]

/-! ## A body's numbering -/

/-- A body's nodes and ledger rows are numbered by position. -/
structure Numbered (requirements : List SolvedRequirement) (source : TypedSource) : Prop where
  nodes : source.nodes.map Node.occurrenceId =
    (List.range source.nodes.length).map (OccurrenceId.mk source.owner)
  ledger : requirements.map (·.id) = (List.range requirements.length).map RequirementId.mk

namespace Numbered

variable {requirements : List SolvedRequirement} {source : TypedSource}

theorem lookupNode? (numbered : Numbered requirements source) {index : Nat} {node : Node}
    (at_index : source.nodes[index]? = some node) :
    source.lookupNode? ⟨source.owner, index⟩ = some node :=
  find?_of_positions numbered.nodes (fun _ _ equal => by injection equal) at_index

/-- Rewrite the semantic search to a positional read, including beyond the last node. -/
theorem lookupNode?_eq_getElem? (numbered : Numbered requirements source) (index : Nat) :
    source.lookupNode? ⟨source.owner, index⟩ = source.nodes[index]? := by
  cases h : source.nodes[index]? with
  | some node => exact numbered.lookupNode? h
  | none =>
    apply List.find?_eq_none.mpr
    intro node member
    simp only [decide_eq_true_eq]
    intro equal
    have inRange := numbered.nodes ▸ List.mem_map_of_mem (f := Node.occurrenceId) member
    rw [equal] at inRange
    obtain ⟨i, hi, he⟩ := List.mem_map.mp inRange
    cases he
    exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp h)) (List.mem_range.mp hi)

theorem lookupExpression? (numbered : Numbered requirements source) {index : Nat}
    {node : ExpressionNode} (at_index : source.nodes[index]? = some (.expression node)) :
    source.lookupExpression? ⟨⟨source.owner, index⟩⟩ = some node := by
  simp [TypedSource.lookupExpression?, numbered.lookupNode? at_index]

theorem lookupStatement? (numbered : Numbered requirements source) {index : Nat}
    {node : StatementNode} (at_index : source.nodes[index]? = some (.statement node)) :
    source.lookupStatement? ⟨⟨source.owner, index⟩⟩ = some node := by
  simp [TypedSource.lookupStatement?, numbered.lookupNode? at_index]

theorem findRequirement (numbered : Numbered requirements source) {index : Nat}
    {row : SolvedRequirement} (at_index : requirements[index]? = some row) :
    requirements.find? (fun candidate => decide (candidate.id = ⟨index⟩)) = some row :=
  find?_of_positions numbered.ledger (fun _ _ equal => by injection equal) at_index

end Numbered

/-! ## A catalog list's identities -/

/-- Whether each number is greater than the one before it. -/
def increasing : List Nat → Bool
  | first :: second :: rest => first < second && increasing (second :: rest)
  | _ => true

theorem pairwise_of_increasing : ∀ {numbers : List Nat},
    increasing numbers = true → numbers.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | first :: second :: rest, holds => by
      have parts : first < second ∧ increasing (second :: rest) = true := by
        simpa [increasing] using holds
      have tail := pairwise_of_increasing parts.2
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro later member
      rcases List.mem_cons.mp member with equal | member
      · exact equal ▸ parts.1
      · exact Nat.lt_trans parts.1 ((List.pairwise_cons.mp tail).1 later member)

/-- No identity of the list is of the module: a list of the libraries under the module's. -/
def Apart (module : Workspace.ModuleId) (ids : List Resolved.DeclarationId) : Prop :=
  ∀ id ∈ ids, id.moduleId ≠ module

namespace Apart

variable {module : Workspace.ModuleId}

theorem append {base own : List Resolved.DeclarationId} (lower : Apart module base)
    (upper : Apart module own) : Apart module (base ++ own) :=
  fun id member => (List.mem_append.mp member).elim (lower id) (upper id)

/-- A search by an identity of the module passes over the whole list. -/
theorem find?_append {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    (apart : Apart module (base.map key)) {id : Resolved.DeclarationId}
    (same : id.moduleId = module) :
    (base ++ own).find? (fun candidate => decide (key candidate = id)) =
      own.find? (fun candidate => decide (key candidate = id)) := by
  have none : base.find? (fun candidate => decide (key candidate = id)) = none := by
    refine List.find?_eq_none.mpr fun candidate member => ?_
    simp only [decide_eq_true_eq]
    intro equal
    exact apart _ (List.mem_map_of_mem (f := key) member) (equal ▸ same)
  simp [List.find?_append, none]

end Apart

/-- Identities of one module at increasing indices: a catalog list's, as loaded. -/
structure Sorted (module : Workspace.ModuleId) (ids : List Resolved.DeclarationId) : Prop where
  modules : ids.map (·.moduleId) = List.replicate ids.length module
  indices : increasing (ids.map (·.declarationIndex)) = true

namespace Sorted

variable {module : Workspace.ModuleId} {ids : List Resolved.DeclarationId}

theorem nodup (sorted : Sorted module ids) : ids.Nodup :=
  List.Pairwise.of_map (·.declarationIndex)
    (fun _ _ less equal => Nat.lt_irrefl _ (equal ▸ less))
    (pairwise_of_increasing sorted.indices)

theorem moduleId (sorted : Sorted module ids) {id : Resolved.DeclarationId}
    (member : id ∈ ids) : id.moduleId = module := by
  have mapped : id.moduleId ∈ ids.map (·.moduleId) := List.mem_map_of_mem member
  rw [sorted.modules] at mapped
  exact (List.mem_replicate.mp mapped).2

/-- The entry at a position is the one a search by its identity finds. -/
theorem find? {α : Type} {key : α → Resolved.DeclarationId} {list : List α}
    (sorted : Sorted module (list.map key)) {index : Nat} {element : α}
    (at_index : list[index]? = some element) :
    list.find? (fun candidate => decide (key candidate = key element)) = some element :=
  find?_key_of_getElem? sorted.nodup at_index

/-- A list sorted in one module holds no identity of another. -/
theorem apart (sorted : Sorted module ids) {other : Workspace.ModuleId}
    (differ : other ≠ module) : Apart other ids :=
  fun _ member same => differ (same.symm.trans (sorted.moduleId member))

/-- The entry at a position of a library's own list is the one a search by its identity
finds in the list that has the entries of the libraries under it first. -/
theorem find?_append_own {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    (apart : Apart module (base.map key)) (sorted : Sorted module (own.map key))
    {index : Nat} {element : α} (at_index : own[index]? = some element) :
    (base ++ own).find? (fun candidate => decide (key candidate = key element)) =
      some element := by
  have member : key element ∈ own.map key :=
    List.mem_map_of_mem (List.mem_of_getElem? at_index)
  rw [apart.find?_append (sorted.moduleId member)]
  exact sorted.find? at_index

/-- No identity occurs twice in a library's list put after the lists under it. -/
theorem nodup_append {baseIds : List Resolved.DeclarationId} (baseNodup : baseIds.Nodup)
    (apart : Apart module baseIds) (sorted : Sorted module ids) : (baseIds ++ ids).Nodup :=
  List.nodup_append.mpr ⟨baseNodup, sorted.nodup, fun id inBase other inOwn same =>
    apart id inBase (by rw [same]; exact sorted.moduleId inOwn)⟩

end Sorted

/-- A method's two indices in a single library, packed using a stride greater than every
method index. The writer may interleave bodies of different implementations. -/
def methodKeys (methods : List MethodDefinition) : List Nat :=
  let stride := methods.foldl (fun n m => max n (m.id.methodIndex + 1)) 1
  (methods.map (·.id)).map fun id => id.implementation.declarationIndex * stride + id.methodIndex

/-- Check adjacent keys directly when the bodies are in identity order. -/
def distinctKeys (keys : List Nat) : Bool :=
  increasing keys || increasing keys.mergeSort

private theorem nodup_of_distinctKeys {keys : List Nat} (check : distinctKeys keys = true) :
    keys.Nodup := by
  have nodup {xs : List Nat} (h : increasing xs = true) : xs.Nodup :=
    (pairwise_of_increasing h).imp Nat.ne_of_lt
  cases Bool.or_eq_true_iff.mp check with
  | inl h => exact nodup h
  | inr h => exact (List.mergeSort_perm keys _).nodup_iff.mp (nodup h)

private theorem nodup_of_map {α β : Type} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) : xs.Nodup :=
  List.Pairwise.of_map f (fun _ _ differ same => differ (congrArg f same)) h

/-- Each catalog list of a library's own program is sorted in its module. The equations
reduce on numeric indices. Method bodies may appear in any order. -/
structure ProgramSorted (module : Workspace.ModuleId) (program : Program) : Prop where
  functionModules : program.signatures.functions.map (·.id.moduleId) =
    List.replicate program.signatures.functions.length module
  functionIndices :
    increasing (program.signatures.functions.map (·.id.declarationIndex)) = true
  traitModules : program.signatures.traits.map (·.id.moduleId) =
    List.replicate program.signatures.traits.length module
  traitIndices : increasing (program.signatures.traits.map (·.id.declarationIndex)) = true
  implementationModules : program.signatures.implementations.map (·.id.moduleId) =
    List.replicate program.signatures.implementations.length module
  implementationIndices :
    increasing (program.signatures.implementations.map (·.id.declarationIndex)) = true
  dataTypeModules : program.signatures.dataTypes.map (·.id.moduleId) =
    List.replicate program.signatures.dataTypes.length module
  dataTypeIndices :
    increasing (program.signatures.dataTypes.map (·.id.declarationIndex)) = true
  definitionModules : program.functions.map (·.body.owner.moduleId) =
    List.replicate program.functions.length module
  definitionIndices :
    increasing (program.functions.map (·.body.owner.declarationIndex)) = true
  methodModules : program.methods.map (·.id.implementation.moduleId) =
    List.replicate program.methods.length module
  methodIndices : distinctKeys (methodKeys program.methods) = true

/-- No identity in a program's catalog lists is of the module: the program of the libraries
under the module's library. -/
structure ProgramApart (module : Workspace.ModuleId) (program : Program) : Prop where
  functions : Apart module (program.signatures.functions.map (·.id))
  traits : Apart module (program.signatures.traits.map (·.id))
  implementations : Apart module (program.signatures.implementations.map (·.id))
  dataTypes : Apart module (program.signatures.dataTypes.map (·.id))
  definitions : Apart module (program.functions.map (·.body.owner))
  methods : Apart module (program.methods.map (·.id.implementation))

/-- No identity occurs twice in a catalog list of the program. -/
structure ProgramDistinct (program : Program) : Prop where
  functions : (program.signatures.functions.map (·.id)).Nodup
  traits : (program.signatures.traits.map (·.id)).Nodup
  implementations : (program.signatures.implementations.map (·.id)).Nodup
  dataTypes : (program.signatures.dataTypes.map (·.id)).Nodup
  definitions : (program.functions.map (·.body.owner)).Nodup
  methods : (program.methods.map (·.id)).Nodup

namespace ProgramSorted

variable {module : Workspace.ModuleId} {program : Program}

theorem functions (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.functions.map (·.id)) :=
  ⟨by simpa [List.map_map, Function.comp_def] using sorted.functionModules,
    by simpa [List.map_map, Function.comp_def] using sorted.functionIndices⟩

theorem traits (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.traits.map (·.id)) :=
  ⟨by simpa [List.map_map, Function.comp_def] using sorted.traitModules,
    by simpa [List.map_map, Function.comp_def] using sorted.traitIndices⟩

theorem implementations (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.implementations.map (·.id)) :=
  ⟨by simpa [List.map_map, Function.comp_def] using sorted.implementationModules,
    by simpa [List.map_map, Function.comp_def] using sorted.implementationIndices⟩

theorem dataTypes (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.dataTypes.map (·.id)) :=
  ⟨by simpa [List.map_map, Function.comp_def] using sorted.dataTypeModules,
    by simpa [List.map_map, Function.comp_def] using sorted.dataTypeIndices⟩

/-- The loaded bodies of the functions, by their owners. -/
theorem definitions (sorted : ProgramSorted module program) :
    Sorted module (program.functions.map (·.body.owner)) :=
  ⟨by simpa [List.map_map, Function.comp_def] using sorted.definitionModules,
    by simpa [List.map_map, Function.comp_def] using sorted.definitionIndices⟩

theorem methodIds (sorted : ProgramSorted module program) :
    (program.methods.map (·.id)).Nodup :=
  nodup_of_map (nodup_of_distinctKeys sorted.methodIndices)

theorem methodModule (sorted : ProgramSorted module program) {id : Resolved.DeclarationId}
    (member : id ∈ program.methods.map (·.id.implementation)) : id.moduleId = module := by
  have h := List.mem_map_of_mem (f := Resolved.DeclarationId.moduleId) member
  rw [List.map_map] at h
  exact (List.mem_replicate.mp (sorted.methodModules ▸ h)).2

/-- The function's entry at a position is the one a search by its identity finds. -/
theorem function? (sorted : ProgramSorted module program) {index : Nat}
    {signature : ProgramFunctionSignature}
    (at_index : program.signatures.functions[index]? = some signature) :
    program.signatures.functions.find? (fun candidate => decide (candidate.id = signature.id)) =
      some signature :=
  sorted.functions.find? at_index

theorem trait? (sorted : ProgramSorted module program) {index : Nat}
    {signature : ProgramTraitSignature}
    (at_index : program.signatures.traits[index]? = some signature) :
    program.signatures.trait? signature.id = some signature :=
  sorted.traits.find? at_index

theorem implementation? (sorted : ProgramSorted module program) {index : Nat}
    {signature : ProgramImplementationSignature}
    (at_index : program.signatures.implementations[index]? = some signature) :
    program.signatures.implementation? signature.id = some signature :=
  sorted.implementations.find? at_index

theorem dataType? (sorted : ProgramSorted module program) {index : Nat}
    {signature : ProgramDataSignature}
    (at_index : program.signatures.dataTypes[index]? = some signature) :
    program.signatures.dataType? signature.id = some signature :=
  sorted.dataTypes.find? at_index

/-- The loaded body at a position is the one a search by its owner finds. -/
theorem definition? (sorted : ProgramSorted module program) {index : Nat}
    {definition : FunctionDefinition} (at_index : program.functions[index]? = some definition) :
    program.functions.find?
        (fun candidate => decide (candidate.body.owner = definition.body.owner)) =
      some definition :=
  sorted.definitions.find? at_index

/-- A library's own program holds no identity of another module. -/
theorem apart (sorted : ProgramSorted module program) {other : Workspace.ModuleId}
    (differ : other ≠ module) : ProgramApart other program :=
  ⟨sorted.functions.apart differ, sorted.traits.apart differ,
    sorted.implementations.apart differ, sorted.dataTypes.apart differ,
    sorted.definitions.apart differ, fun _ h same => differ (same.symm.trans (sorted.methodModule h))⟩

theorem distinct (sorted : ProgramSorted module program) : ProgramDistinct program :=
  ⟨sorted.functions.nodup, sorted.traits.nodup, sorted.implementations.nodup,
    sorted.dataTypes.nodup, sorted.definitions.nodup, sorted.methodIds⟩

end ProgramSorted

end Solcore.Prove.Load

/-! ## A library on the one under it -/

namespace Solcore.SourceSemantics.Program

open Solcore.Frontend

/-- A program with `own`'s definitions after `base`'s: a library's program, on the program
of the library under it. -/
def extend (base own : Program) : Program := {
  signatures := {
    functions := base.signatures.functions ++ own.signatures.functions
    implRules := base.signatures.implRules ++ own.signatures.implRules
    traits := base.signatures.traits ++ own.signatures.traits
    implementations := base.signatures.implementations ++ own.signatures.implementations
    dataTypes := base.signatures.dataTypes ++ own.signatures.dataTypes
    contracts := base.signatures.contracts ++ own.signatures.contracts }
  functions := base.functions ++ own.functions
  methods := base.methods ++ own.methods }

/-- `program` holds everything `base` holds, at the same places: each list of `base` is a
prefix of `program`'s. -/
structure Extends (base program : Program) : Prop where
  functions : base.signatures.functions <+: program.signatures.functions
  implRules : base.signatures.implRules <+: program.signatures.implRules
  traits : base.signatures.traits <+: program.signatures.traits
  implementations : base.signatures.implementations <+: program.signatures.implementations
  dataTypes : base.signatures.dataTypes <+: program.signatures.dataTypes
  contracts : base.signatures.contracts <+: program.signatures.contracts
  definitions : base.functions <+: program.functions
  methods : base.methods <+: program.methods

namespace Extends

theorem refl (program : Program) : program.Extends program :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem trans {base middle program : Program} (lower : base.Extends middle)
    (upper : middle.Extends program) : base.Extends program :=
  ⟨lower.functions.trans upper.functions, lower.implRules.trans upper.implRules,
    lower.traits.trans upper.traits, lower.implementations.trans upper.implementations,
    lower.dataTypes.trans upper.dataTypes, lower.contracts.trans upper.contracts,
    lower.definitions.trans upper.definitions, lower.methods.trans upper.methods⟩

/-! What `base` holds or finds, `program` holds or finds. A membership of another list goes
by the list's field (`extend.methods.subset member`), and a search of another list by
`find?_of_prefix`. -/

variable {base program : Program}

theorem function_mem (extend : base.Extends program) {signature : ProgramFunctionSignature}
    (member : signature ∈ base.signatures.functions) :
    signature ∈ program.signatures.functions :=
  extend.functions.subset member

theorem definition_mem (extend : base.Extends program) {definition : FunctionDefinition}
    (member : definition ∈ base.functions) : definition ∈ program.functions :=
  extend.definitions.subset member

theorem method_mem (extend : base.Extends program) {definition : MethodDefinition}
    (member : definition ∈ base.methods) : definition ∈ program.methods :=
  extend.methods.subset member

theorem trait? (extend : base.Extends program) {id : Resolved.DeclarationId}
    {signature : ProgramTraitSignature} (found : base.signatures.trait? id = some signature) :
    program.signatures.trait? id = some signature :=
  Solcore.Prove.Load.find?_of_prefix extend.traits found

theorem implementation? (extend : base.Extends program) {id : Resolved.DeclarationId}
    {signature : ProgramImplementationSignature}
    (found : base.signatures.implementation? id = some signature) :
    program.signatures.implementation? id = some signature :=
  Solcore.Prove.Load.find?_of_prefix extend.implementations found

theorem dataType? (extend : base.Extends program) {id : Resolved.DeclarationId}
    {signature : ProgramDataSignature}
    (found : base.signatures.dataType? id = some signature) :
    program.signatures.dataType? id = some signature :=
  Solcore.Prove.Load.find?_of_prefix extend.dataTypes found

/-- The rules evidence is checked against: the builtin ones, then the catalog's. -/
theorem resolutionRules (extend : base.Extends program) :
    base.signatures.resolutionRules <+: program.signatures.resolutionRules := by
  obtain ⟨rest, equal⟩ := extend.implRules
  exact ⟨rest, by simp [ProgramSignatures.resolutionRules, ← equal]⟩

end Extends

theorem extends_extend (base own : Program) : base.Extends (base.extend own) :=
  ⟨List.prefix_append _ _, List.prefix_append _ _, List.prefix_append _ _,
    List.prefix_append _ _, List.prefix_append _ _, List.prefix_append _ _,
    List.prefix_append _ _, List.prefix_append _ _⟩

/-! What `own` holds, `base.extend own` holds. -/

variable {base own : Program}

theorem function_mem_extend {signature : ProgramFunctionSignature}
    (member : signature ∈ own.signatures.functions) :
    signature ∈ (base.extend own).signatures.functions :=
  List.mem_append_right _ member

theorem definition_mem_extend {definition : FunctionDefinition}
    (member : definition ∈ own.functions) : definition ∈ (base.extend own).functions :=
  List.mem_append_right _ member

theorem method_mem_extend {definition : MethodDefinition}
    (member : definition ∈ own.methods) : definition ∈ (base.extend own).methods :=
  List.mem_append_right _ member

end Solcore.SourceSemantics.Program

/-! ## A library's own entries in its program

A library's program is `base.extend own`: `own` is sorted in the library's module, and
`base`, the program of the libraries under it, holds no identity of that module. -/

namespace Solcore.Prove.Load

open Solcore.Frontend
open Solcore.SourceSemantics

variable {module : Workspace.ModuleId} {base own : Program}

theorem ProgramApart.extend (lower : ProgramApart module base)
    (upper : ProgramApart module own) : ProgramApart module (base.extend own) :=
  ⟨by simpa only [Program.extend, List.map_append] using lower.functions.append upper.functions,
    by simpa only [Program.extend, List.map_append] using lower.traits.append upper.traits,
    by simpa only [Program.extend, List.map_append] using
      lower.implementations.append upper.implementations,
    by simpa only [Program.extend, List.map_append] using lower.dataTypes.append upper.dataTypes,
    by simpa only [Program.extend, List.map_append] using
      lower.definitions.append upper.definitions,
    by simpa only [Program.extend, List.map_append] using lower.methods.append upper.methods⟩

theorem ProgramDistinct.extend (lower : ProgramDistinct base) (apart : ProgramApart module base)
    (sorted : ProgramSorted module own) : ProgramDistinct (base.extend own) := by
  refine ⟨by simpa only [Program.extend, List.map_append] using
      sorted.functions.nodup_append lower.functions apart.functions,
    by simpa only [Program.extend, List.map_append] using
      sorted.traits.nodup_append lower.traits apart.traits,
    by simpa only [Program.extend, List.map_append] using
      sorted.implementations.nodup_append lower.implementations apart.implementations,
    by simpa only [Program.extend, List.map_append] using
      sorted.dataTypes.nodup_append lower.dataTypes apart.dataTypes,
    by simpa only [Program.extend, List.map_append] using
      sorted.definitions.nodup_append lower.definitions apart.definitions, ?_⟩
  simp only [Program.extend, List.map_append, List.nodup_append]
  refine ⟨lower.methods, sorted.methodIds, ?_⟩
  intro id inBase other inOwn equal
  subst other
  have owner {ms : List MethodDefinition} (h : id ∈ ms.map (·.id)) :
      id.implementation ∈ ms.map (·.id.implementation) := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem hm
  exact apart.methods _ (owner inBase) (sorted.methodModule (owner inOwn))

namespace ProgramSorted

/-- The function's entry at a position of the library's own list is the one a search of
the library's program by its identity finds. -/
theorem function?_extend (sorted : ProgramSorted module own) (apart : ProgramApart module base)
    {index : Nat} {signature : ProgramFunctionSignature}
    (at_index : own.signatures.functions[index]? = some signature) :
    (base.extend own).signatures.functions.find?
        (fun candidate => decide (candidate.id = signature.id)) = some signature :=
  sorted.functions.find?_append_own apart.functions at_index

theorem trait?_extend (sorted : ProgramSorted module own) (apart : ProgramApart module base)
    {index : Nat} {signature : ProgramTraitSignature}
    (at_index : own.signatures.traits[index]? = some signature) :
    (base.extend own).signatures.trait? signature.id = some signature :=
  sorted.traits.find?_append_own apart.traits at_index

theorem implementation?_extend (sorted : ProgramSorted module own)
    (apart : ProgramApart module base) {index : Nat}
    {signature : ProgramImplementationSignature}
    (at_index : own.signatures.implementations[index]? = some signature) :
    (base.extend own).signatures.implementation? signature.id = some signature :=
  sorted.implementations.find?_append_own apart.implementations at_index

theorem dataType?_extend (sorted : ProgramSorted module own) (apart : ProgramApart module base)
    {index : Nat} {signature : ProgramDataSignature}
    (at_index : own.signatures.dataTypes[index]? = some signature) :
    (base.extend own).signatures.dataType? signature.id = some signature :=
  sorted.dataTypes.find?_append_own apart.dataTypes at_index

/-- The loaded body at a position of the library's own list is the one a search of the
library's program by its owner finds. -/
theorem definition?_extend (sorted : ProgramSorted module own)
    (apart : ProgramApart module base) {index : Nat} {definition : FunctionDefinition}
    (at_index : own.functions[index]? = some definition) :
    (base.extend own).functions.find?
        (fun candidate => decide (candidate.body.owner = definition.body.owner)) =
      some definition :=
  sorted.definitions.find?_append_own apart.definitions at_index

end ProgramSorted

end Solcore.Prove.Load
