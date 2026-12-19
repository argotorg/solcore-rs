import Solcore.Prove.Determinism.FaultCalls

/-! Occurrences, evidence and calls. Each child comparison is on the last shared successful prefix. -/
namespace Solcore.Prove.Determinism.FaultExpressions
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local instance : FormAdmission := .withFaults
local notation "Form" => ExpressionFormEvaluates p c d s env
local notation "Bad" => ExpressionFormFaults p c d s env
local notation "Expr" => ExpressionEvaluates p c d s env
local notation "BadExpr" => ExpressionFaults p c d s env
local notation "Args" => ExpressionsEvaluate p c d s env
local notation "BadArgs" => ExpressionsFault p c d s env

private theorem list_fault (fault : RequirementsFault c d ids goals failed) : RequirementListFaults c d ids failed := by
  induction fault with
  | head f => exact .head f
  | tail prod _ ih => exact .tail prod ih

theorem occurrence (src : sourceOK s) (mem : ContainsExpression s i n)
    (raw : Form h n.form n.requirements n.coercions a mid)
    (formIH : Compared (Form h n.form n.requirements n.coercions) (Bad h n.form n.requirements n.coercions) a mid)
    (pathIH : NoFault (CoercionPathFaults p c d mid n.coercions a)) : NoFault (BadExpr h i) := by
  intro _ _ bad
  cases bad <;> expose_names
  case missing => exact ExpressionAbsentIn.excludes_contains absent mem
  all_goals cases expression_eq src mem contains
  case form => exact formIH.safe fault
  case coercion =>
    obtain ⟨rfl, rfl⟩ := formIH.agrees form
    exact pathIH fault
  all_goals rw [form_eq] at raw; exact ExpressionCases.descriptor_excludes_form lookup read descriptor raw

theorem generalized (frame : CoveredFrame p c d s) (hp : heapOK h) (mem : ContainsExpression s i n)
    (shape : n.form = .reference name (.local binder)) (layout : OrdinaryRequirementLayout n.requirements n.coercions ids)
    (l : Environment.LooksUp env binder loc) (r : Heap.Reads h loc cell) (desc : cell.generalized = some g)
    (inst : LocalSchemeRuntimeInstantiation c d g.binder n.rawType ids σ produced)
    (pathIH : NoFault (CoercionPathFaults p c d h n.coercions (.closure (g.instantiate σ (produced ++ d.applySubstitution σ))))) :
    NoFault (BadExpr h i) := by
  intro _ _ bad
  cases bad <;> expose_names
  case missing => exact ExpressionAbsentIn.excludes_contains absent mem
  all_goals cases expression_eq frame.source mem contains
  case form =>
    rw [shape] at fault
    cases fault with
    | localUnbound _ no => exact no.excludes_lookup l
    | localDangling _ l' no => cases l.functional l'; exact no.excludes_read r
    | localUninitialized _ l' r' empty _ _ => cases l.functional l'; cases r.functional r'; cases desc.symm.trans empty
  case coercion => rw [shape] at form; exact ExpressionCases.descriptor_excludes_form l r desc form
  all_goals
    cases shape.symm.trans form_eq
    cases owned_eq layout (by assumption)
    cases l.functional lookup
    cases r.functional read
    cases Option.some.inj (desc.symm.trans descriptor)
  case generalizedLocalRequirement => exact inst.produces.excludes_list_fault frame.ledger (list_fault fault)
  case generalizedLocalCoercion =>
    cases (dictionary_functional frame.ledger inst.produces instantiation.produces).2
    rw [generalized_action_eq ((heapOK_read hp r).2 _ desc).1 inst instantiation] at pathIH
    exact pathIH fault

theorem localRead (l : Environment.LooksUp env binder loc) (r : Heap.Reads h loc cell)
    (ready : (∃ v, cell.value = some v) ∨ ∃ a b, cell.type = .mapping a b) :
    NoFault (Bad h (.reference name (.local binder)) ids path) := by
  intro _ _ fault
  cases fault with
  | localUnbound _ no => exact no.excludes_lookup l
  | localDangling _ l' no => cases l.functional l'; exact no.excludes_read r
  | localUninitialized _ l' r' _ empty no =>
    cases l.functional l'; cases r.functional r'
    rcases ready with ⟨_, val⟩ | mapping
    · cases val.symm.trans empty
    · exact no mapping

theorem direct (f : CoveredDispatch p c d) (ok : faultFormOK (.call callee args (.declaration i)) ids path)
    (mem : ContainsExpression s callee n) (argsIH : Compared (Args h args) (BadArgs h args) vs mid)
    (prod : DirectCallProducesEvidence c d ids path i.predicates dict)
    (callIH : NoFault (CallableFaults p c d dict mid (.global ⟨i,dict⟩) vs)) :
    NoFault (Bad h (.call callee args (.declaration i)) ids path) := by
  intro _ _ bad
  cases bad <;> expose_names
  case directCalleeMissing => exact ExpressionAbsentIn.excludes_contains absent mem
  case directArguments => exact argsIH.safe fault
  case directRequirements => exact prod.excludes_signature_fault f.ledger layout fault
  case directApply =>
    obtain ⟨rfl, rfl⟩ := argsIH.agrees arguments_evaluate
    cases direct_dictionary_eq f.ledger (admittedForm_success (policy := .withFaults) ok) prod call_evidence
    exact callIH fault

theorem callable_shape (run : CallableApplies p c d inv h fn xs v k) : CallableValue fn := by cases run <;> trivial

theorem indirect {m : IndirectCallResolution} (fnIH : Compared (Expr h callee) (BadExpr h callee) fn fnHeap)
    (callable : CallableValue fn) (argsIH : Compared (Args fnHeap args) (BadArgs fnHeap args) vs argHeap)
    (before : ValuesPack vs packed)
    (conv : Compared (CoercionPathExecutes p c d argHeap m.argumentCoercions packed)
      (CoercionPathFaults p c d argHeap m.argumentCoercions packed) converted mid)
    (after : ValuesPack applied converted) (srcArity : args.length = m.argumentCount) (arity : applied.length = m.argumentCount)
    (callIH : ∀ {inv}, NoFault (CallableFaults p c d inv mid fn applied)) :
    NoFault (Bad h (.call callee args (.indirect m)) ids path) := by
  intro _ _ bad
  cases bad <;> expose_names
  case indirectCallee => exact fnIH.safe fault
  all_goals obtain ⟨rfl, rfl⟩ := fnIH.agrees callee_evaluates
  case indirectNotCallable => exact not_callable callable
  case indirectArguments => exact argsIH.safe fault
  case indirectSourceArity => exact mismatch srcArity.symm
  all_goals obtain ⟨rfl, rfl⟩ := argsIH.agrees arguments_evaluate
  case indirectArgumentCoercion => cases before.functional pack; exact conv.safe fault
  case indirectApply =>
    cases before.functional pack_before
    obtain ⟨rfl, rfl⟩ := conv.agrees argument_coercions
    cases ValuesPack.injective_of_length_eq after pack_after (arity.trans applied_arity.symm)
    exact callIH fault

theorem methodCall (cat : FaultCatalog p) (f : CoveredDispatch p c d)
    (layout : OrdinaryRequirementLayout ids path owned) (argsIH : Compared (Args h args) (BadArgs h args) vs mid)
    (sel : MethodSelected p c d name method tys owned b dict) (child : NoFault (BodyFaults p b dict mid vs)) :
    NoFault (Bad h (.methodCall trait method tys args) ids path) := by
  intro _ _ bad
  cases bad with
  | methodCallArguments _ bad => exact argsIH.safe bad
  | methodCallRequirement layout' _ bad => cases owned_eq layout layout'; exact FaultCalls.method_available f.ledger sel bad
  | methodCallBody layout' args' other bad =>
    cases owned_eq layout layout'
    obtain ⟨rfl, rfl⟩ := MethodSelection.method_functional cat.selection f.ledger sel other
    obtain ⟨rfl, rfl⟩ := argsIH.agrees args'
    exact child bad

theorem integerMethod (cat : FaultCatalog p) (f : CoveredDispatch p c d) (meaning : SignedLiteralDenotes lit res.rawValue z)
    (sel : FromIntegerMethodSelected p c d res.requirement res.targetType b dict)
    (child : NoFault (BodyFaults p b dict h [.integer z])) : NoFault (Bad h (.fromIntegerLiteral lit res) ids path) := by
  intro _ _ bad; cases bad with
  | fromIntegerRequirement _ _ bad => exact FaultCalls.int_available f.ledger sel bad
  | fromIntegerBody _ meaning' _ _ other bad =>
    cases ExpressionCases.signed_eq meaning meaning'
    obtain ⟨rfl, rfl⟩ := MethodSelection.integer_functional cat.selection f.ledger sel other
    exact child bad

/-- `Int.fromInteger` at another type than a builtin integer type faults only as its argument
does or as the selected `fromInteger`'s body does. -/
theorem fromIntegerMethod (cat : FaultCatalog p) (f : CoveredDispatch p c d)
    (layout : OrdinaryRequirementLayout ids path [requirement])
    (argIH : Compared (Expr h argument) (BadExpr h argument) (.integer z) mid)
    (sel : FromIntegerMethodSelected p c d requirement target b dict)
    (child : NoFault (BodyFaults p b dict mid [.integer z])) :
    NoFault (Bad h (.fromInteger argument target) ids path) := by
  intro _ _ bad
  cases bad with
  | fromIntegerArgument _ bad => exact argIH.safe bad
  | fromIntegerUnavailable layout' _ bad =>
    cases owned_eq layout layout'
    exact FaultCalls.int_available f.ledger sel bad
  | fromIntegerMethodBody layout' a _ other bad =>
    cases owned_eq layout layout'
    obtain ⟨same, rfl⟩ := argIH.agrees a
    cases same
    obtain ⟨rfl, rfl⟩ := MethodSelection.integer_functional cat.selection f.ledger sel other
    exact child bad

end Solcore.Prove.Determinism.FaultExpressions
