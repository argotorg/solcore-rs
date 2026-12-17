import Solcore.Prove.Determinism.Terminal.FormCases

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
private local instance callCasesPolicy : FormAdmission := .withFaults
variable {fr : Frame}
local notation "Call" => CallableFaults fr.program fr.context fr.evidence

theorem builtinFault (b : BuiltinFaults fn.id vs r) :
    Agrees (Call dict h (.builtin fn) vs) r h := by
  obtain ⟨fn⟩ := fn
  intro _ _ bad
  cases bad with
  | notCallable no => exact (no trivial).elim
  | builtinArity no => exact (no b.argument_count.symm).elim
  | builtinArgumentType _ wrong =>
    cases b <;> cases wrong with
    | head actual ne => cases actual; exact (ne rfl).elim
    | tail _ f => cases f
  | builtinFaults other => cases b <;> cases other <;> exact ⟨rfl, rfl⟩

theorem globalFault (a : Ready fr h) (inst : FunctionInstantiates fr.program fn.instantiation body)
    (child : Agrees (BodyFaults fr.program body fn.evidence h args) reason k) :
    Agrees (Call dict h (.global fn) args) reason k := by
  intro _ _ bad; cases bad with
  | notCallable no => exact (no trivial).elim
  | globalSignatureMissing absent => cases inst with | intro sig _ eq _ _ _ _ _ => exact (absent _ sig eq.symm).elim
  | globalBodyMissing absent => cases inst with | intro _ mem eq owner _ _ _ _ => exact (absent _ mem (owner.trans eq.symm)).elim
  | globalArity other ne => cases function_instance_eq a.catalog.success inst other; exact child (.arity ne)
  | globalBody other eq f => cases function_instance_eq a.catalog.success inst other; exact child (eq ▸ f)

theorem builtinApply (vs : Compared (Args fr h es) (ArgsBad fr h es) vals mid)
    (b : BuiltinFaults fn vals reason) :
    Agrees (FormBad fr h (.call callee es (.builtinFunction fn)) ids path) reason mid := by
  intro _ _ bad; cases bad with
  | builtinArguments _ f => exact (vs.safe f).elim
  | builtinApply _ other f => obtain ⟨rfl, rfl⟩ := vs.agrees other; exact builtinFault (fr := fr) b f

/-- `Int.fromInteger` at a program's type faults only in the body of the `fromInteger` its
requirement selects, which the selection fixes. -/
theorem fromIntegerBody (a : Ready fr h) (layout : OrdinaryRequirementLayout ids path [requirement])
    (v : Compared (Expr fr h e) (ExprBad fr h e) (.integer z) mid)
    (sel : FromIntegerMethodSelected fr.program fr.context fr.evidence requirement target body dict)
    (child : Agrees (BodyFaults fr.program body dict mid [.integer z]) r k) :
    Agrees (FormBad fr h (.fromInteger e target) ids path) r k := by
  intro _ _ bad; cases bad with
  | fromIntegerArgument _ f => exact (v.safe f).elim
  | fromIntegerUnavailable lo _ f =>
    cases owned_eq layout lo
    exact (FaultCalls.int_available a.covered.ledger sel f).elim
  | fromIntegerMethodBody lo run _ other f =>
    cases owned_eq layout lo
    obtain ⟨same, rfl⟩ := v.agrees run
    cases same
    obtain ⟨rfl, rfl⟩ :=
      MethodSelection.integer_functional a.catalog.selection a.covered.ledger sel other
    exact child f

theorem methodBody (a : Ready fr h) (layout : OrdinaryRequirementLayout ids path own)
    (vs : Compared (Args fr h es) (ArgsBad fr h es) vals mid)
    (sel : MethodSelected fr.program fr.context fr.evidence name method tys own body dict)
    (child : Agrees (BodyFaults fr.program body dict mid vals) r k) :
    Agrees (FormBad fr h (.methodCall trait method tys es) ids path) r k := by
  intro _ _ bad; cases bad with
  | methodCallArguments _ f => exact (vs.safe f).elim
  | methodCallRequirement lo _ f => cases owned_eq layout lo; exact (FaultCalls.method_available a.covered.ledger sel f).elim
  | methodCallBody lo other sel' f =>
    cases owned_eq layout lo
    obtain ⟨rfl, rfl⟩ := MethodSelection.method_functional a.catalog.selection a.covered.ledger sel sel'
    obtain ⟨rfl, rfl⟩ := vs.agrees other
    exact child f

/-- A literal at a program's type faults only in the body of the `fromInteger` its requirement
selects, which the selection fixes. -/
theorem literalBody (a : Ready fr h)
    (meaning : SignedLiteralDenotes lit res.rawValue z)
    (sel : FromIntegerMethodSelected fr.program fr.context fr.evidence res.requirement
      res.targetType body dict)
    (child : Agrees (BodyFaults fr.program body dict h [.integer z]) r k) :
    Agrees (FormBad fr h (.fromIntegerLiteral lit res) ids path) r k := by
  intro _ _ bad; cases bad with
  | fromIntegerRequirement _ _ f => exact (FaultCalls.int_available a.covered.ledger sel f).elim
  | fromIntegerBody _ meaning' _ _ other f =>
    cases ExpressionCases.signed_eq meaning meaning'
    obtain ⟨rfl, rfl⟩ := MethodSelection.integer_functional a.catalog.selection a.covered.ledger sel other
    exact child f

theorem directBody (a : Ready fr h) (mem : ContainsExpression fr.source callee n)
    (ok : faultFormOK (.call callee es (.declaration i)) ids path)
    (vs : Compared (Args fr h es) (ArgsBad fr h es) vals mid)
    (prod : DirectCallProducesEvidence fr.context fr.evidence ids path i.predicates dict)
    (child : Agrees (Call dict mid (.global ⟨i,dict⟩) vals) r k) :
    Agrees (FormBad fr h (.call callee es (.declaration i)) ids path) r k := by
  intro _ _ bad; cases bad with
  | directCalleeMissing no => exact (ExpressionAbsentIn.excludes_contains no mem).elim
  | directArguments _ _ f => exact (vs.safe f).elim
  | directRequirements _ lo f => exact (prod.excludes_signature_fault a.covered.ledger lo f).elim
  | directApply other prod' f =>
    obtain ⟨rfl, rfl⟩ := vs.agrees other
    cases direct_dictionary_eq a.covered.ledger (admittedForm_success (policy := .withFaults) ok) prod prod'
    exact child f

theorem indirectApply (fn : Compared (Expr fr h callee) (ExprBad fr h callee) v mid)
    (shape : CallableValue v) (vs : Compared (Args fr mid es) (ArgsBad fr mid es) vals ah)
    (empty : m.argumentCoercions = []) (arity : es.length = m.argumentCount)
    (len : vals.length = m.argumentCount) (child : ∀ {dict}, Agrees (Call dict ah v vals) r k) :
    Agrees (FormBad fr h (.call callee es (.indirect m)) ids path) r k := by
  intro _ _ bad; cases bad <;> expose_names
  case indirectCallee => exact (fn.safe fault).elim
  all_goals obtain ⟨eq, rfl⟩ := fn.agrees callee_evaluates; cases eq
  case indirectNotCallable => exact (not_callable shape).elim
  case indirectArguments => exact (vs.safe fault).elim
  case indirectSourceArity => exact (mismatch arity.symm).elim
  all_goals obtain ⟨rfl, rfl⟩ := vs.agrees arguments_evaluate
  case indirectArgumentCoercion => rw [empty] at fault; cases fault
  case indirectApply =>
    rw [empty] at argument_coercions; cases argument_coercions
    cases ValuesPack.injective_of_length_eq pack_before pack_after (len.trans applied_arity.symm)
    exact child fault

end Solcore.Prove.Determinism.Terminal
