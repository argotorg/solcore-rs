import Solcore.Prove.Load.Basic

/-!
# Loading K documents: lookups in a loaded program

The semantics finds a node, a ledger row and a catalog entry by comparing identities, and an
identity holds a module's name: comparing two by evaluation costs the kernel milliseconds.
A loaded program is numbered so that a lookup is a position instead:

* `Numbered`: node `k` of a body has occurrence `k` and row `k` of its ledger has
  requirement `k`. `Numbered.lookupExpression?`, `Numbered.lookupStatement?` and
  `Numbered.findRequirement` turn `list[k]? = some x` into the lookup's result.
* `Sorted`: a catalog list's identities are of one module, at increasing indices.
  `Sorted.find?` does the same for a catalog list, and `Sorted.find?_append` skips the list
  of another module.
* `Program.extend` puts a library's definitions after the ones of the library under it, and
  `Program.Extends` is what relates the two: each list of the base is a prefix.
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

/-- A search by an identity of another module passes over the whole list. -/
theorem find?_append {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    (sorted : Sorted module (base.map key)) {id : Resolved.DeclarationId}
    (other : id.moduleId ≠ module) :
    (base ++ own).find? (fun candidate => decide (key candidate = id)) =
      own.find? (fun candidate => decide (key candidate = id)) := by
  have none : base.find? (fun candidate => decide (key candidate = id)) = none := by
    refine List.find?_eq_none.mpr fun candidate member => ?_
    have same := sorted.moduleId (List.mem_map_of_mem (f := key) member)
    simp only [decide_eq_true_eq]
    intro equal
    exact other (equal ▸ same)
  simp [List.find?_append, none]

/-- The entry at a position of a library's own list is the one a search by its identity
finds in the list that has the entries of the library under it first. -/
theorem find?_append_own {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    {baseModule : Workspace.ModuleId} (baseSorted : Sorted baseModule (base.map key))
    (sorted : Sorted module (own.map key)) (differ : module ≠ baseModule)
    {index : Nat} {element : α} (at_index : own[index]? = some element) :
    (base ++ own).find? (fun candidate => decide (key candidate = key element)) =
      some element := by
  have member : key element ∈ own.map key :=
    List.mem_map_of_mem (List.mem_of_getElem? at_index)
  rw [baseSorted.find?_append (fun same => differ ((sorted.moduleId member).symm.trans same))]
  exact sorted.find? at_index

/-- No identity occurs twice in the lists of two libraries put together. -/
theorem nodup_append {baseModule : Workspace.ModuleId} {baseIds : List Resolved.DeclarationId}
    (baseSorted : Sorted baseModule baseIds) (sorted : Sorted module ids)
    (differ : module ≠ baseModule) : (baseIds ++ ids).Nodup :=
  List.nodup_append.mpr ⟨baseSorted.nodup, sorted.nodup, fun _ inBase _ inOwn same =>
    differ ((sorted.moduleId inOwn).symm.trans (same ▸ baseSorted.moduleId inBase))⟩

end Sorted

/-- Each catalog list of a library's own program is sorted in the library's module. Every
field is an equation that holds by reduction with no identity compared, so the kernel checks
it in time linear in the lists. -/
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

end Solcore.SourceSemantics.Program
