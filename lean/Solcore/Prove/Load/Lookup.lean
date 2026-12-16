import Solcore.Prove.Load.Basic

/-!
# Loading SAIL documents: lookups in a loaded program

The semantics finds a node, a ledger row and a catalog entry by comparing identities, and an
identity holds a module's name: comparing two by evaluation costs the kernel milliseconds.
A loaded program is numbered so that a lookup is a position instead:

* `Numbered`: node `k` of a body has occurrence `k` and row `k` of its ledger has
  requirement `k`. `Numbered.lookupExpression?`, `Numbered.lookupStatement?` and
  `Numbered.findRequirement` turn `list[k]? = some x` into the lookup's result.
* `Sorted`: a SAIL list has increasing indices in one module. A native list has
  distinct full declaration identities, in the producer's order.
  `Sorted.find?` does the same for a catalog list.
* `Program.extend` puts a library's definitions after the ones of the library under it, and
  `Program.Extends` is what relates the two: each list of the base is a prefix.
* `Apart`: the prefix holds no identity owned by the fragment. A search by an owned
  identity passes over such a list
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

/-- Put a key before the first key that is not smaller. -/
def insertKey (key : Nat) : List Nat → List Nat
  | [] => [key]
  | first :: rest => if key ≤ first then key :: first :: rest else first :: insertKey key rest

/-- Insertion sort, structurally recursive so that the kernel reduces it (`List.mergeSort` is by
well-founded recursion). On keys that increase but for a few, each insertion stops at once. -/
def sortKeys : List Nat → List Nat
  | [] => []
  | first :: rest => insertKey first (sortKeys rest)

private theorem insertKey_perm (key : Nat) : ∀ keys : List Nat, (insertKey key keys).Perm (key :: keys)
  | [] => .refl _
  | first :: rest => by
      unfold insertKey
      split
      · exact .refl _
      · exact ((insertKey_perm key rest).cons first).trans (.swap key first rest)

private theorem sortKeys_perm : ∀ keys : List Nat, (sortKeys keys).Perm keys
  | [] => .refl _
  | first :: rest => (insertKey_perm first _).trans ((sortKeys_perm rest).cons first)

/-- Check adjacent keys directly when the bodies are in identity order, and after sorting
otherwise. -/
def distinctKeys (keys : List Nat) : Bool :=
  increasing keys || increasing (sortKeys keys)

private theorem nodup_of_distinctKeys {keys : List Nat} (check : distinctKeys keys = true) :
    keys.Nodup := by
  have nodup {xs : List Nat} (h : increasing xs = true) : xs.Nodup :=
    (pairwise_of_increasing h).imp Nat.ne_of_lt
  cases Bool.or_eq_true_iff.mp check with
  | inl h => exact nodup h
  | inr h => exact (sortKeys_perm keys).nodup_iff.mp (nodup h)

private theorem nodup_of_map {α β : Type} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) : xs.Nodup :=
  List.Pairwise.of_map f (fun _ _ differ same => differ (congrArg f same)) h

/-- Whether a module is in the list, by decided equality. -/
def hasModule (ms : List Workspace.ModuleId) (m : Workspace.ModuleId) : Bool :=
  ms.any fun n => decide (n = m)

theorem hasModule_iff {ms : List Workspace.ModuleId} {m : Workspace.ModuleId} :
    hasModule ms m = true ↔ m ∈ ms := by
  unfold hasModule
  rw [List.any_eq_true]
  exact ⟨fun ⟨n, member, same⟩ => of_decide_eq_true same ▸ member,
    fun member => ⟨m, member, decide_eq_true rfl⟩⟩

/-- SAIL assigns one fresh module to a library. A source fragment specifies its exact
declaration identities, so it can share local indices, or even a module, with its prefix. A
source library whose modules are its own is scoped by its modules: an identity's key is its
module's position in the list times `stride`, plus its declaration index. -/
inductive IdScope where
  | module (id : Workspace.ModuleId)
  | declarations (ids : List Resolved.DeclarationId)
  | modules (ids : List Workspace.ModuleId) (stride : Nat)

instance : Coe Workspace.ModuleId IdScope := ⟨.module⟩

namespace IdScope

def Owns : IdScope → Resolved.DeclarationId → Prop
  | .module m, id => id.moduleId = m
  | .declarations ids, id => id ∈ ids
  | .modules ms _, id => id.moduleId ∈ ms

/-- The single-module equation shares the module constant across large catalogs. -/
def Covers (scope : IdScope) (entries : List Resolved.DeclarationId) : Prop :=
  match scope with
  | .module m => entries.map (·.moduleId) = List.replicate entries.length m
  | .declarations ids => entries.all ids.contains = true
  | .modules ms _ => entries.all (fun id => hasModule ms id.moduleId) = true

theorem owns_of_covers {scope : IdScope} {entries : List Resolved.DeclarationId}
    (covers : scope.Covers entries) {id : Resolved.DeclarationId} (h : id ∈ entries) :
    scope.Owns id := by
  cases scope with
  | module m => exact (List.mem_replicate.mp (covers ▸ List.mem_map_of_mem h)).2
  | declarations ids => exact List.contains_iff_mem.mp (List.all_eq_true.mp covers id h)
  | modules ms _ => exact hasModule_iff.mp (List.all_eq_true.mp covers id h)

/-- Only uniqueness of the image is needed. Catalog and resolver order stay independent. -/
def key : IdScope → Resolved.DeclarationId → Nat
  | .module _, id => id.declarationIndex
  | .declarations ids, id => ids.idxOf id
  | .modules ms stride, id => ms.idxOf id.moduleId * stride + id.declarationIndex

/-- SAIL's increasing indices, and a native fragment's distinct positions in its name table or
in its modules. -/
def ordered : IdScope → List Nat → Bool
  | .module _, keys => increasing keys
  | .declarations _, keys => distinctKeys keys
  | .modules _ _, keys => distinctKeys keys

theorem nodup_of_ordered {scope : IdScope} {keys : List Nat} (h : scope.ordered keys = true) :
    keys.Nodup := by
  cases scope with
  | module _ => exact (pairwise_of_increasing h).imp (fun less => Nat.ne_of_lt less)
  | declarations _ => exact nodup_of_distinctKeys h
  | modules _ _ => exact nodup_of_distinctKeys h

def disjoint : IdScope → IdScope → Bool
  | .module m, .module n => decide (m ≠ n)
  | .declarations ids, .module m | .module m, .declarations ids =>
    ids.all fun id => decide (id.moduleId ≠ m)
  | .declarations xs, .declarations ys => xs.all fun id => !ys.contains id
  | .modules ms _, .module m | .module m, .modules ms _ => !hasModule ms m
  | .modules ms _, .declarations ids | .declarations ids, .modules ms _ =>
    ids.all fun id => !hasModule ms id.moduleId
  | .modules xs _, .modules ys _ => xs.all fun m => !hasModule ys m

theorem excludes {x y : IdScope} (h : x.disjoint y = true) {id : Resolved.DeclarationId}
    (hx : x.Owns id) (hy : y.Owns id) : False := by
  cases x <;> cases y <;> simp only [disjoint, Owns, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at *
  · exact h (hx.symm.trans hy)
  · exact h id hy hx
  · exact Bool.noConfusion ((hasModule_iff.mpr (hx ▸ hy)).symm.trans h)
  · exact h id hx hy
  · have yes := List.contains_iff_mem.mpr hy
    exact Bool.noConfusion (yes.symm.trans (h id hx))
  · exact Bool.noConfusion ((hasModule_iff.mpr hy).symm.trans (h id hx))
  · exact Bool.noConfusion ((hasModule_iff.mpr (hy ▸ hx)).symm.trans h)
  · exact Bool.noConfusion ((hasModule_iff.mpr hx).symm.trans (h id hy))
  · exact Bool.noConfusion ((hasModule_iff.mpr hy).symm.trans (h _ hx))

end IdScope

/-- No identity of the list is of the module: a list of the libraries under the module's. -/
def Apart (module : IdScope) (ids : List Resolved.DeclarationId) : Prop :=
  ∀ id ∈ ids, ¬ module.Owns id

namespace Apart

variable {module : IdScope}

theorem append {base own : List Resolved.DeclarationId} (lower : Apart module base)
    (upper : Apart module own) : Apart module (base ++ own) :=
  fun id member => (List.mem_append.mp member).elim (lower id) (upper id)

/-- A search by an identity of the module passes over the whole list. -/
theorem find?_append {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    (apart : Apart module (base.map key)) {id : Resolved.DeclarationId}
    (same : module.Owns id) :
    (base ++ own).find? (fun candidate => decide (key candidate = id)) =
      own.find? (fun candidate => decide (key candidate = id)) := by
  have none : base.find? (fun candidate => decide (key candidate = id)) = none := by
    refine List.find?_eq_none.mpr fun candidate member => ?_
    simp only [decide_eq_true_eq]
    intro equal
    exact apart _ (List.mem_map_of_mem (f := key) member) (equal ▸ same)
  simp [List.find?_append, none]

end Apart

/-- Full identities of a catalog list, in the order supplied by its producer. -/
structure Sorted (module : IdScope) (ids : List Resolved.DeclarationId) : Prop where
  modules : module.Covers ids
  indices : module.ordered (ids.map module.key) = true

namespace Sorted

variable {module : IdScope} {ids : List Resolved.DeclarationId}

theorem nodup (sorted : Sorted module ids) : ids.Nodup :=
  nodup_of_map (IdScope.nodup_of_ordered sorted.indices)

theorem owns (sorted : Sorted module ids) {id : Resolved.DeclarationId}
    (member : id ∈ ids) : module.Owns id :=
  IdScope.owns_of_covers sorted.modules member

/-- The entry at a position is the one a search by its identity finds. -/
theorem find? {α : Type} {key : α → Resolved.DeclarationId} {list : List α}
    (sorted : Sorted module (list.map key)) {index : Nat} {element : α}
    (at_index : list[index]? = some element) :
    list.find? (fun candidate => decide (key candidate = key element)) = some element :=
  find?_key_of_getElem? sorted.nodup at_index

/-- A list sorted in one module holds no identity of another. -/
theorem apart (sorted : Sorted module ids) {other : IdScope}
    (differ : other.disjoint module = true) : Apart other ids :=
  fun _ member same => IdScope.excludes differ same (sorted.owns member)

/-- The entry at a position of a library's own list is the one a search by its identity
finds in the list that has the entries of the libraries under it first. -/
theorem find?_append_own {α : Type} {key : α → Resolved.DeclarationId} {base own : List α}
    (apart : Apart module (base.map key)) (sorted : Sorted module (own.map key))
    {index : Nat} {element : α} (at_index : own[index]? = some element) :
    (base ++ own).find? (fun candidate => decide (key candidate = key element)) =
      some element := by
  have member : key element ∈ own.map key :=
    List.mem_map_of_mem (List.mem_of_getElem? at_index)
  rw [apart.find?_append (sorted.owns member)]
  exact sorted.find? at_index

/-- No identity occurs twice in a library's list put after the lists under it. -/
theorem nodup_append {baseIds : List Resolved.DeclarationId} (baseNodup : baseIds.Nodup)
    (apart : Apart module baseIds) (sorted : Sorted module ids) : (baseIds ++ ids).Nodup :=
  List.nodup_append.mpr ⟨baseNodup, sorted.nodup, fun id inBase other inOwn same =>
    apart id inBase (by rw [same]; exact sorted.owns inOwn)⟩

end Sorted

/-- A method's two indices in a single library, packed using a stride greater than every
method index. The writer may interleave bodies of different implementations. -/
def methodKeys (module : IdScope) (methods : List MethodDefinition) : List Nat :=
  let stride := methods.foldl (fun n m => max n (m.id.methodIndex + 1)) 1
  (methods.map (·.id)).map fun id => module.key id.implementation * stride + id.methodIndex

/-- The identity and position checks for the lists actually published, in their given order. -/
structure ProgramSorted (module : IdScope) (program : Program) : Prop where
  functionModules : module.Covers (program.signatures.functions.map (·.id))
  functionIndices : module.ordered ((program.signatures.functions.map (·.id)).map module.key) = true
  traitModules : module.Covers (program.signatures.traits.map (·.id))
  traitIndices : module.ordered ((program.signatures.traits.map (·.id)).map module.key) = true
  implementationModules : module.Covers (program.signatures.implementations.map (·.id))
  implementationIndices : module.ordered ((program.signatures.implementations.map (·.id)).map module.key) = true
  dataTypeModules : module.Covers (program.signatures.dataTypes.map (·.id))
  dataTypeIndices : module.ordered ((program.signatures.dataTypes.map (·.id)).map module.key) = true
  contractModules : module.Covers (program.signatures.contracts.map (·.id))
  contractIndices : module.ordered ((program.signatures.contracts.map (·.id)).map module.key) = true
  definitionModules : module.Covers (program.functions.map (·.body.owner))
  definitionIndices : module.ordered ((program.functions.map (·.body.owner)).map module.key) = true
  methodModules : module.Covers (program.methods.map (·.id.implementation))
  methodIndices : distinctKeys (methodKeys module program.methods) = true

/-- No identity in a program's catalog lists is of the module: the program of the libraries
under the module's library. -/
structure ProgramApart (module : IdScope) (program : Program) : Prop where
  functions : Apart module (program.signatures.functions.map (·.id))
  traits : Apart module (program.signatures.traits.map (·.id))
  implementations : Apart module (program.signatures.implementations.map (·.id))
  dataTypes : Apart module (program.signatures.dataTypes.map (·.id))
  contracts : Apart module (program.signatures.contracts.map (·.id))
  definitions : Apart module (program.functions.map (·.body.owner))
  methods : Apart module (program.methods.map (·.id.implementation))

/-- No identity occurs twice in a catalog list of the program. -/
structure ProgramDistinct (program : Program) : Prop where
  functions : (program.signatures.functions.map (·.id)).Nodup
  traits : (program.signatures.traits.map (·.id)).Nodup
  implementations : (program.signatures.implementations.map (·.id)).Nodup
  dataTypes : (program.signatures.dataTypes.map (·.id)).Nodup
  contracts : (program.signatures.contracts.map (·.id)).Nodup
  definitions : (program.functions.map (·.body.owner)).Nodup
  methods : (program.methods.map (·.id)).Nodup

namespace ProgramSorted

variable {module : IdScope} {program : Program}

theorem functions (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.functions.map (·.id)) :=
  ⟨sorted.functionModules, sorted.functionIndices⟩

theorem traits (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.traits.map (·.id)) :=
  ⟨sorted.traitModules, sorted.traitIndices⟩

theorem implementations (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.implementations.map (·.id)) :=
  ⟨sorted.implementationModules, sorted.implementationIndices⟩

theorem dataTypes (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.dataTypes.map (·.id)) :=
  ⟨sorted.dataTypeModules, sorted.dataTypeIndices⟩

theorem contracts (sorted : ProgramSorted module program) :
    Sorted module (program.signatures.contracts.map (·.id)) :=
  ⟨sorted.contractModules, sorted.contractIndices⟩

/-- The loaded bodies of the functions, by their owners. -/
theorem definitions (sorted : ProgramSorted module program) :
    Sorted module (program.functions.map (·.body.owner)) :=
  ⟨sorted.definitionModules, sorted.definitionIndices⟩

theorem methodIds (sorted : ProgramSorted module program) :
    (program.methods.map (·.id)).Nodup :=
  nodup_of_map (nodup_of_distinctKeys sorted.methodIndices)

theorem methodModule (sorted : ProgramSorted module program) {id : Resolved.DeclarationId}
    (member : id ∈ program.methods.map (·.id.implementation)) : module.Owns id :=
  IdScope.owns_of_covers sorted.methodModules member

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

theorem contract? (sorted : ProgramSorted module program) {index : Nat} {signature : ProgramContractSignature}
    (at_index : program.signatures.contracts[index]? = some signature) :
    program.signatures.contract? signature.id = some signature :=
  sorted.contracts.find? at_index

/-- The loaded body at a position is the one a search by its owner finds. -/
theorem definition? (sorted : ProgramSorted module program) {index : Nat}
    {definition : FunctionDefinition} (at_index : program.functions[index]? = some definition) :
    program.functions.find?
        (fun candidate => decide (candidate.body.owner = definition.body.owner)) =
      some definition :=
  sorted.definitions.find? at_index

/-- A library's own program holds no identity of another module. -/
theorem apart (sorted : ProgramSorted module program) {other : IdScope}
    (differ : other.disjoint module = true) : ProgramApart other program :=
  ⟨sorted.functions.apart differ, sorted.traits.apart differ,
    sorted.implementations.apart differ, sorted.dataTypes.apart differ, sorted.contracts.apart differ,
    sorted.definitions.apart differ, fun _ h same => IdScope.excludes differ same (sorted.methodModule h)⟩

theorem distinct (sorted : ProgramSorted module program) : ProgramDistinct program :=
  ⟨sorted.functions.nodup, sorted.traits.nodup, sorted.implementations.nodup,
    sorted.dataTypes.nodup, sorted.contracts.nodup, sorted.definitions.nodup, sorted.methodIds⟩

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

theorem contract? (extend : base.Extends program) {id : Resolved.DeclarationId}
    {signature : ProgramContractSignature} (found : base.signatures.contract? id = some signature) :
    program.signatures.contract? id = some signature :=
  Solcore.Prove.Load.find?_of_prefix extend.contracts found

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

variable {module : IdScope} {base own : Program}

theorem ProgramApart.extend (lower : ProgramApart module base)
    (upper : ProgramApart module own) : ProgramApart module (base.extend own) :=
  ⟨by simpa only [Program.extend, List.map_append] using lower.functions.append upper.functions,
    by simpa only [Program.extend, List.map_append] using lower.traits.append upper.traits,
    by simpa only [Program.extend, List.map_append] using
      lower.implementations.append upper.implementations,
    by simpa only [Program.extend, List.map_append] using lower.dataTypes.append upper.dataTypes,
    by simpa only [Program.extend, List.map_append] using lower.contracts.append upper.contracts,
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
      sorted.contracts.nodup_append lower.contracts apart.contracts,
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

theorem contract?_extend (sorted : ProgramSorted module own) (apart : ProgramApart module base)
    {index : Nat} {signature : ProgramContractSignature}
    (at_index : own.signatures.contracts[index]? = some signature) :
    (base.extend own).signatures.contract? signature.id = some signature :=
  sorted.contracts.find?_append_own apart.contracts at_index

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
