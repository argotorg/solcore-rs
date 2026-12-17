import Solcore.Prove.Determinism.Terminal.Comparison

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
variable {fr : Frame}
private local instance formCasesPolicy : FormAdmission := .withFaults

local notation "Dead" h:arg e:arg x:arg y:arg => Failed (Expr fr h e) (ExprBad fr h e) x y
local notation "DeadArgs" h:arg es:arg x:arg y:arg => Failed (Args fr h es) (ArgsBad fr h es) x y
local notation "Live" h:arg e:arg x:arg y:arg => Compared (Expr fr h e) (ExprBad fr h e) x y
local notation "LiveArgs" h:arg es:arg x:arg y:arg => Compared (Args fr h es) (ArgsBad fr h es) x y
local notation "AtForm" h:arg f:arg ids:arg path:arg x:arg y:arg => Agrees (FormBad fr h f ids path) x y

-- A competing rule that continues past a fault requires a success of that same child.
local macro "firstChild " bad:ident " by " child:ident : tactic =>
  `(tactic| (cases $bad:ident <;> first
    | exact Failed.agrees $child:ident (by assumption)
    | exact (Failed.excludes $child:ident (by assumption)).elim))

theorem formOccurrence (a : Ready fr h) (mem : ContainsExpression fr.source i n)
    (raw : FormBad fr h n.form n.requirements n.coercions r k)
    (eq : Agrees (FormBad fr h n.form n.requirements n.coercions) r k) :
    Agrees (ExprBad fr h i) r k := by
  intro _ _ bad
  cases bad <;> expose_names
  case missing => exact (ExpressionAbsentIn.excludes_contains absent mem).elim
  all_goals cases expression_eq a.covered.source mem contains
  case form => exact eq fault
  case coercion =>
    exact ((form_determines a.catalog form a.covered a.heap
      (admittedForm_of_contains a.covered.source mem)).safe raw).elim
  all_goals
    rw [form_eq] at raw
    cases raw with
    | localUnbound _ no => exact (no.excludes_lookup lookup).elim
    | localDangling _ other no => cases lookup.functional other; exact (no.excludes_read read).elim
    | localUninitialized _ other rr empty _ _ =>
      cases lookup.functional other; cases read.functional rr; cases descriptor.symm.trans empty

theorem stringArguments (ds : DeadArgs h es r k) : AtForm h (.stringPrim op es) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem stringHalt (vs : LiveArgs h es vals mid) (halt : Dynamic.StringPrim.Halts op vals mid r k) :
    AtForm h (.stringPrim op es) ids path r k := by
  intro _ _ bad; cases bad with
  | stringPrimArguments _ f => exact (vs.safe f).elim
  | stringPrimHalts _ other stop => obtain ⟨rfl, rfl⟩ := vs.agrees other; exact halt.functional stop

theorem unaryChild (ds : Dead h e r k) : AtForm h (.unary op e) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem binaryLeft (ds : Dead h e r k) : AtForm h (.binary e op right) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem binaryRight (left : Live h l x mid) (gate : EvaluatesRightOperand op x)
    (ds : Dead mid e reason k) : AtForm h (.binary l op e) ids path reason k := by
  intro _ _ bad; cases bad <;> expose_names
  case binaryLeft => exact (left.safe fault).elim
  all_goals obtain ⟨eq, rfl⟩ := left.agrees left_evaluates; cases eq
  case binaryLeftOperand => exact (gate.excludes_invalid invalid).elim
  case binaryRight => exact ds.agrees fault
  case binaryApply => exact (ds.excludes right_evaluates).elim

theorem binaryPanic (layout : OrdinaryRequirementLayout ids path []) (left : Live h l x mid)
    (gate : EvaluatesRightOperand op x) (right : Live mid e y k)
    (panic : BinaryValuePanics (operandType? fr.source l) op x y code) :
    AtForm h (.binary l op e) ids path (.panic code) k := by
  intro _ _ bad; cases bad <;> expose_names
  case binaryLeft => exact (left.safe fault).elim
  all_goals obtain ⟨eq, rfl⟩ := left.agrees left_evaluates; cases eq
  case binaryLeftOperand => exact (gate.excludes_invalid invalid).elim
  case binaryRight => exact (right.safe fault).elim
  case binaryApply =>
    cases owned_eq layout (by assumption)
    obtain ⟨rfl, rfl⟩ := right.agrees right_evaluates
    cases fault with
    | primitive invalid => exact (invalid.excludes_value_panic panic).elim
    | panic other => exact ⟨congrArg _ (panic.functional other), rfl⟩
    | requirement f => cases f
    | method _ sel => cases sel

theorem conditionChild (ds : Dead h e r k) : AtForm h (.conditional e yes no) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem conditionBranch (b : Bool) (cond : Live h e (.bool b) mid)
    (eq : Agrees (ExprBad fr mid (if b then yes else no)) r k) :
    AtForm h (.conditional e yes no) ids path r k := by
  intro _ _ bad; cases bad <;> expose_names
  case conditionalCondition => exact (cond.safe fault).elim
  all_goals obtain ⟨same, rfl⟩ := cond.agrees condition_evaluates
  case conditionalType => cases same; exact (not_boolean trivial).elim
  all_goals cases same; exact eq fault

theorem constructorChild (valid : SourceSemantics.DataConstructorInstantiation.Valid fr.context ctor)
    (ds : DeadArgs h es r k) : AtForm h (.constructor ctor es) ids path r k := by
  intro _ _ bad; cases bad with
  | constructorArgument _ f => exact ds.agrees f
  | constructorMetadata _ f => exact (CoreLowering.CompatibleExpressionConstructors.metadata_fault_excluded valid f).elim

theorem memberChild (ds : Dead h e r k) : AtForm h (.member e name idx) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem fromIntegerChild (ds : Dead h e r k) : AtForm h (.fromInteger e target) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem builtinArgs (ds : DeadArgs h es r k) :
    AtForm h (.call callee es (.builtinFunction fn)) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem methodArgs (ds : DeadArgs h es r k) :
    AtForm h (.methodCall trait method tys es) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem directArgs (present : ContainsExpression fr.source callee n) (ds : DeadArgs h es r k) :
    AtForm h (.call callee es (.declaration i)) ids path r k := by
  intro _ _ bad
  cases bad <;> first
    | exact (ExpressionAbsentIn.excludes_contains (by assumption) present).elim
    | exact ds.agrees (by assumption)
    | exact (ds.excludes (by assumption)).elim

theorem indirectCallee (ds : Dead h callee r k) :
    AtForm h (.call callee es (.indirect m)) ids path r k := by
  intro _ _ bad; firstChild bad by ds

theorem indirectArgs (fn : Live h callee v mid) (shape : CallableValue v) (ds : DeadArgs mid es r k) :
    AtForm h (.call callee es (.indirect m)) ids path r k := by
  intro _ _ bad; cases bad <;> expose_names
  case indirectCallee => exact (fn.safe fault).elim
  all_goals obtain ⟨eq, rfl⟩ := fn.agrees callee_evaluates; cases eq
  case indirectNotCallable => exact (not_callable shape).elim
  case indirectArguments => exact ds.agrees fault
  all_goals exact (ds.excludes arguments_evaluate).elim

end Solcore.Prove.Determinism.Terminal
