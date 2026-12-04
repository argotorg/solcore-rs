import Solcore.SourceSemantics.Dynamic.Preservation

/-! Executable identity checks for retained code, catalogs and incoming runtime data. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

def binderOK (binder : TypedBinder) : Bool :=
  binder.scheme.quantified.all (binder.scheme.body.freeVariables.contains ·)

theorem binderOK_iff {b : TypedBinder} : binderOK b = true ↔
    ∀ x ∈ b.scheme.quantified, x ∈ b.scheme.body.freeVariables := by simp [binderOK]

def itemOK : ForItemForm → Bool
  | .letDecl b (some _) => binderOK b
  | _ => true

def statementBindersOK : StatementForm → Bool
  | .letDecl b (some _) => binderOK b
  | .forLoop init _ post _ => init.all itemOK && post.all itemOK
  | _ => true

/-- Empty predicates or an empty output path fix the signature part immediately.
Distinct requirement IDs let D2 recover it by removing the path's IDs. -/
def directLayoutOK (predicates : List ProgramPredicate) (ids : List RequirementId) (path : List CoercionStep) : Bool :=
  predicates.isEmpty || path.isEmpty || decide ids.Nodup

theorem directLayoutOK_iff : directLayoutOK predicates ids path = true ↔ predicates = [] ∨ path = [] ∨ ids.Nodup := by
  simp [directLayoutOK, or_assoc]

/-- The default preserves the success-only API. D5 selects the stricter policy locally. -/
class FormAdmission where
  compareFaults : Bool

abbrev FormAdmission.successOnly : FormAdmission := ⟨false⟩
abbrev FormAdmission.withFaults : FormAdmission := ⟨true⟩
instance : FormAdmission := .successOnly

def admittedFormOK [policy : FormAdmission] (form : ExpressionForm) (ids : List RequirementId) (path : List CoercionStep) : Bool :=
  match form with
  | .call _ _ (.declaration i) =>
    if policy.compareFaults then i.predicates.isEmpty || path.isEmpty else directLayoutOK i.predicates ids path
  | .index .. => !policy.compareFaults
  | _ => true

abbrev successFormOK := @admittedFormOK .successOnly
abbrev faultFormOK := @admittedFormOK .withFaults

theorem admittedFormOK_stringPrim [FormAdmission] (op : StringPrim) (args : List ExpressionId)
    (ids : List RequirementId) (path : List CoercionStep) :
    admittedFormOK (.stringPrim op args) ids path = true := rfl

theorem admittedForm_success [policy : FormAdmission] (ok : admittedFormOK form ids path) : successFormOK form ids path := by
  cases form <;> try rfl
  case call res =>
    cases res <;> try rfl
    case declaration i =>
      change directLayoutOK i.predicates ids path = true
      change (if policy.compareFaults then i.predicates.isEmpty || path.isEmpty else directLayoutOK i.predicates ids path) = true at ok
      split at ok
      · exact Bool.or_eq_true_iff.mpr (.inl ok)
      · exact ok

variable [policy : FormAdmission]

def nodeOK : Node → Bool
  | .expression n => admittedFormOK n.form n.requirements n.coercions
  | .statement n => statementBindersOK n.form

def sourceOK (s : TypedSource) : Bool :=
  decide (nodeOccurrenceIds s).Nodup && s.nodes.all nodeOK

theorem sourceOK_iff {s : TypedSource} : sourceOK s = true ↔
    NodeOccurrencesUnique s ∧ ∀ n ∈ s.nodes, nodeOK n = true := by
  simp [sourceOK, NodeOccurrencesUnique]

theorem occurrence_eq {s : TypedSource} (good : sourceOK s = true)
    {a b : Node} (ha : a ∈ s.nodes) (hb : b ∈ s.nodes) (id : a.occurrenceId = b.occurrenceId) :
    a = b := StructuralSubstitution.eq_of_mem_of_mapped_nodup (sourceOK_iff.mp good).1 ha hb id

theorem expression_eq {id : ExpressionId} (good : sourceOK s = true)
    (ha : ContainsExpression s id a) (hb : ContainsExpression s id b) : a = b :=
  let unique := (sourceOK_iff.mp good).1
  Option.some.inj ((lookupExpression?_complete unique ha).symm.trans (lookupExpression?_complete unique hb))

theorem admittedForm_of_contains {id : ExpressionId} (good : sourceOK s) (mem : ContainsExpression s id n) :
    admittedFormOK n.form n.requirements n.coercions := (sourceOK_iff.mp good).2 _ mem.1

theorem successForm_of_contains {id : ExpressionId} (good : sourceOK s) (mem : ContainsExpression s id n) :
    successFormOK n.form n.requirements n.coercions := admittedForm_success (admittedForm_of_contains good mem)

theorem statement_eq {id : StatementId} (good : sourceOK s = true)
    (ha : ContainsStatement s id a) (hb : ContainsStatement s id b) : a = b :=
  let unique := (sourceOK_iff.mp good).1
  Option.some.inj ((lookupStatement?_complete unique ha).symm.trans (lookupStatement?_complete unique hb))

theorem statementBinders_of_contains {id : StatementId} (good : sourceOK s = true)
    (h : ContainsStatement s id n) : statementBindersOK n.form = true :=
  (sourceOK_iff.mp good).2 _ h.1

theorem forItems_of_contains {id : StatementId} {cond : ExpressionId} (good : sourceOK s = true)
    (h : ContainsStatement s id n) (form : n.form = .forLoop init cond post body) :
    ∀ item ∈ init ++ post, itemOK item = true := by
  have checked := statementBinders_of_contains good h
  rw [form] at checked
  apply List.all_eq_true.mp
  simpa only [List.all_append, statementBindersOK] using checked

def ledgerOK (rows : List SolvedRequirement) : Bool := decide (rows.map (·.id)).Nodup

omit policy in
theorem ledgerOK_iff {rows : List SolvedRequirement} : ledgerOK rows = true ↔ (rows.map (·.id)).Nodup :=
  decide_eq_true_iff

omit policy in
theorem ledgerOK_context {c : SourceSemantics.Context} (good : ledgerOK c.solvedRequirements = true) :
    RequirementIdsUnique c := ledgerOK_iff.mp good

def definitionOK (d : BodyDefinition) : Bool := sourceOK d.source && ledgerOK d.solvedRequirements

theorem definitionOK_iff {d : BodyDefinition} : definitionOK d = true ↔
    sourceOK d.source = true ∧ (d.solvedRequirements.map (·.id)).Nodup := by simp [definitionOK, ledgerOK]

theorem ledger_eq {d : BodyDefinition} (good : definitionOK d = true)
    {a b : SolvedRequirement} (ha : a ∈ d.solvedRequirements) (hb : b ∈ d.solvedRequirements)
    (id : a.id = b.id) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup (definitionOK_iff.mp good).2 ha hb id

def implementationOK (i : ProgramImplementationSignature) : Bool :=
  decide (i.methods.map (·.name)).Nodup &&
    i.parameters.all ((TypedTraitResolution.predicateParameters i.head).contains ·)

omit policy in
theorem implementationOK_iff {i : ProgramImplementationSignature} : implementationOK i = true ↔
    (i.methods.map (·.name)).Nodup ∧
    ∀ x ∈ i.parameters, TypeParameterOccursInPredicate x i.head := by
  simp [implementationOK, TypedTraitResolution.mem_predicateParameters_iff,
    TypedTraitResolution.ParameterOccursInPredicate, TypeParameterOccursInPredicate]

def programOK (p : Program) : Bool :=
  decide ((p.functions.map (·.body.owner)).Nodup ∧ (p.methods.map (·.id)).Nodup ∧
    (p.signatures.traits.map (·.id)).Nodup ∧ (p.signatures.implementations.map (·.id)).Nodup) &&
    (p.signatures.implementations.all implementationOK &&
      (p.functions.all (fun f => definitionOK f.body) && p.methods.all (fun m => definitionOK m.body)))

structure ProgramFacts (p : Program) : Prop where
  functionOwners : (p.functions.map (·.body.owner)).Nodup
  methodIds : (p.methods.map (·.id)).Nodup
  traitIds : (p.signatures.traits.map (·.id)).Nodup
  implementationIds : (p.signatures.implementations.map (·.id)).Nodup
  implementations : ∀ i ∈ p.signatures.implementations, implementationOK i = true
  functionBodies : ∀ f ∈ p.functions, definitionOK f.body = true
  methodBodies : ∀ m ∈ p.methods, definitionOK m.body = true

theorem programOK_sound {p : Program} (good : programOK p = true) : ProgramFacts p := by
  simp only [programOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨f, m, t, i⟩, impls, fs, ms⟩ := good
  exact ⟨f, m, t, i, impls, fs, ms⟩

namespace ProgramFacts

variable {p : Program} (h : ProgramFacts p)
include h

theorem function_eq {a b : FunctionDefinition} (ha : a ∈ p.functions) (hb : b ∈ p.functions)
    (id : a.body.owner = b.body.owner) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup h.functionOwners ha hb id

theorem method_eq {a b : MethodDefinition} (ha : a ∈ p.methods) (hb : b ∈ p.methods)
    (id : a.id = b.id) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup h.methodIds ha hb id

theorem trait_eq {a b : ProgramTraitSignature}
    (ha : a ∈ p.signatures.traits) (hb : b ∈ p.signatures.traits) (id : a.id = b.id) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup h.traitIds ha hb id

theorem implementation_eq {a b : ProgramImplementationSignature} (ha : a ∈ p.signatures.implementations)
    (hb : b ∈ p.signatures.implementations) (id : a.id = b.id) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup h.implementationIds ha hb id

theorem namedMethod_eq {i : ProgramImplementationSignature} (hi : i ∈ p.signatures.implementations)
    {a b : ProgramImplMethodSignature} (ha : a ∈ i.methods) (hb : b ∈ i.methods)
    (name : a.name = b.name) : a = b :=
  StructuralSubstitution.eq_of_mem_of_mapped_nodup (implementationOK_iff.mp (h.implementations i hi)).1 ha hb name

theorem parameter_occurs {i : ProgramImplementationSignature} (hi : i ∈ p.signatures.implementations)
    (hx : x ∈ i.parameters) : TypeParameterOccursInPredicate x i.head :=
  (implementationOK_iff.mp (h.implementations i hi)).2 x hx

end ProgramFacts

mutual
  def valueOK (v : Value) : Bool :=
    match v with
    | .closure f => sourceOK f.source
    | .product a b => valueOK a && valueOK b
    | .constructed _ xs | .arrayObject _ xs => valuesOK xs
    | .arraySlice base _ _ => valueOK base
    | .mapping _ _ xs => entriesOK xs
    | .unit | .bool _ | .word _ | .integer _ | .string _ | .proxy _ | .global _ | .builtin _
    | .arrayRef .. | .memref .. => true
  termination_by structural v

  def valuesOK (xs : List Value) : Bool :=
    match xs with
    | [] => true
    | v :: rest => valueOK v && valuesOK rest
  termination_by structural xs

  def entriesOK (xs : List (Value × Value)) : Bool :=
    match xs with
    | [] => true
    | (k, v) :: rest => valueOK k && valueOK v && entriesOK rest
  termination_by structural xs
end

theorem valuesOK_iff {xs : List Value} :
    valuesOK xs = true ↔ ∀ x ∈ xs, valueOK x = true := by
  induction xs with
  | nil => simp [valuesOK]
  | cons x xs ih => simp [valuesOK, ih]

theorem entriesOK_iff {xs : List (Value × Value)} : entriesOK xs = true ↔
    ∀ e ∈ xs, valueOK e.1 = true ∧ valueOK e.2 = true := by
  induction xs with
  | nil => simp [entriesOK]
  | cons e xs ih => cases e; simp [entriesOK, ih]

/-- A closure present as data inside a value. Environment locations are leaves. -/
inductive ContainsClosure (f : Closure) : Value → Prop where
  | here : ContainsClosure f (.closure f)
  | left (h : ContainsClosure f a) : ContainsClosure f (.product a b)
  | right (h : ContainsClosure f b) : ContainsClosure f (.product a b)
  | constructorArg (mem : a ∈ xs) (h : ContainsClosure f a) : ContainsClosure f (.constructed i xs)
  | element (mem : a ∈ xs) (h : ContainsClosure f a) : ContainsClosure f (.arrayObject ty xs)
  | base (h : ContainsClosure f a) : ContainsClosure f (.arraySlice a start count)
  | key (mem : (k, v) ∈ xs) (h : ContainsClosure f k) : ContainsClosure f (.mapping kt vt xs)
  | entryValue (mem : (k, v) ∈ xs) (h : ContainsClosure f v) : ContainsClosure f (.mapping kt vt xs)

theorem valueOK_sound (good : valueOK v = true) (inside : ContainsClosure f v) : sourceOK f.source = true := by
  induction inside with
  | here => simpa [valueOK] using good
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp (by simpa only [valueOK] using good)).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp (by simpa only [valueOK] using good)).2
  | base _ ih => exact ih (by simpa only [valueOK] using good)
  | constructorArg mem _ ih | element mem _ ih =>
    exact ih (valuesOK_iff.mp (by simpa only [valueOK] using good) _ mem)
  | key mem _ ih => exact ih (entriesOK_iff.mp (by simpa only [valueOK] using good) _ mem).1
  | entryValue mem _ ih => exact ih (entriesOK_iff.mp (by simpa only [valueOK] using good) _ mem).2

def heapOK (h : Heap) : Bool := h.cells.all fun cell =>
  cell.value.all valueOK && cell.generalized.all (fun g => binderOK g.binder && sourceOK g.source)

theorem heapOK_iff {h : Heap} : heapOK h = true ↔ ∀ cell ∈ h.cells,
    (∀ v, cell.value = some v → valueOK v = true) ∧
    (∀ g, cell.generalized = some g → binderOK g.binder = true ∧ sourceOK g.source = true) := by
  simp [heapOK, Option.all_eq_true]

theorem heapOK_read (good : heapOK h = true) (read : Heap.Reads h loc cell) :
    (∀ v, cell.value = some v → valueOK v = true) ∧
    (∀ g, cell.generalized = some g → binderOK g.binder = true ∧ sourceOK g.source = true) :=
  heapOK_iff.mp good cell read.member

end Solcore.Prove.Determinism
