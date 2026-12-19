import Solcore.Prove.Determinism.FaultExpressions
import Solcore.SourceSemantics.CoreLowering.Internal.Compatible.ExpressionContextualConstructors

namespace Solcore.Prove.Determinism.FaultForms
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Bad" => ExpressionFormFaults p c d s env
local notation "One" h:arg e:arg v:arg k:arg => Compared (ExpressionEvaluates p c d s env h e) (ExpressionFaults p c d s env h e) v k
local notation "Many" h:arg e:arg v:arg k:arg => Compared (ExpressionsEvaluate p c d s env h e) (ExpressionsFault p c d s env h e) v k

theorem stringPrim_not_fault (children : Many h args vs mid) (applies : Dynamic.StringPrim.Applies op vs mid v k) :
    NoFault (Bad h (.stringPrim op args) ids path) := by
  intro _ _ bad
  cases bad with
  | stringPrimArguments _ fault => exact children.safe fault
  | stringPrimHalts _ other halt =>
    obtain ⟨rfl, rfl⟩ := children.agrees other
    exact applies.not_halts halt

/-- Two operand faults use the operand-list law. Two primitive halts use the same middle heap. -/
theorem stringPrim_fault_functional
    (successes : ∀ {vs mid}, ExpressionsEvaluate p c d s env h args vs mid → Many h args vs mid)
    (faults : Unique (ExpressionsFault p c d s env h args)) :
    Unique (Bad h (.stringPrim op args) ids path) := by
  intro _ _ first _ _ second
  cases first with
  | stringPrimArguments _ fault =>
    cases second with
    | stringPrimArguments _ other => exact faults fault other
    | stringPrimHalts _ children _ => exact ((successes children).safe fault).elim
  | stringPrimHalts _ children halt =>
    cases second with
    | stringPrimArguments _ fault => exact ((successes children).safe fault).elim
    | stringPrimHalts _ other halt' =>
      obtain ⟨rfl, rfl⟩ := (successes children).agrees other
      exact halt.functional halt'

theorem unary (layout : OrdinaryRequirementLayout ids path owned) (arg : One h e x mid)
    (child : NoFault (UnaryOperationFaults p c d mid op owned x)) : NoFault (Bad h (.unary op e) ids path) := by
  intro _ _ bad; cases bad with
  | unaryOperand _ fault => exact arg.safe fault
  | unaryApply layout' eval fault =>
    cases owned_eq layout layout'; obtain ⟨rfl, rfl⟩ := arg.agrees eval; exact child fault

theorem binary (layout : OrdinaryRequirementLayout ids path owned) (left : One h l x mid)
    (gate : EvaluatesRightOperand op x) (right : One mid r y k)
    (child : NoFault (BinaryOperationFaults p c d k op (operandType? s l) owned x y)) : NoFault (Bad h (.binary l op r) ids path) := by
  intro _ _ bad
  cases bad with
  | binaryLeft _ fault => exact left.safe fault
  | binaryLeftOperand _ eval invalid => cases (left.agrees eval).1; exact gate.excludes_invalid invalid
  | binaryRight _ eval _ fault => obtain ⟨rfl, rfl⟩ := left.agrees eval; exact right.safe fault
  | binaryApply layout' a _ b fault =>
    cases owned_eq layout layout'
    obtain ⟨rfl, rfl⟩ := left.agrees a
    obtain ⟨rfl, rfl⟩ := right.agrees b
    exact child fault

theorem conditional (flag : Bool) (test : One h e (.bool flag) mid)
    (branch : NoFault (ExpressionFaults p c d s env mid (if flag then yes else no))) :
    NoFault (Bad h (.conditional e yes no) ids path) := by
  intro _ _ bad; cases bad <;> expose_names
  case conditionalCondition => exact test.safe fault
  all_goals obtain ⟨eq, rfl⟩ := test.agrees condition_evaluates
  case conditionalType => cases eq; exact not_boolean trivial
  all_goals cases eq; exact branch fault

private theorem missing (a : ValueAt xs i v) (bad : ValueIndexMissing xs i) : False := by
  induction bad with
  | nil => cases a
  | tail _ ih => cases a with | tail at' => exact ih at'

theorem member (base : One h e (.constructed ctor xs) k) (atIndex : ValueAt xs i v) : NoFault (Bad h (.member e name i) ids path) := by
  intro _ _ bad; cases bad with
  | memberBase _ fault => exact base.safe fault
  | memberShape _ a no => cases (base.agrees a).1; exact no trivial
  | memberIndex _ a bad => cases (base.agrees a).1; exact missing atIndex bad

/-- Mapping reads share both child results with a competing fault. -/
theorem mappingIndex (base : One h e (.mapping kt vt entries) mid) (key : One mid i x k)
    (matchesKey : ValueRuntimeTypeMatches x kt) (result : MappingLookup x entries v ∨ DefaultValue vt v) :
    NoFault (Bad h (.index e i) ids path) := by
  intro _ _ bad
  cases bad <;> expose_names
  case indexBase => exact base.safe fault
  all_goals obtain ⟨eq, rfl⟩ := base.agrees base_evaluates; cases eq
  case indexKey => exact key.safe fault
  case indexShape => exact not_mapping trivial
  all_goals cases (key.agrees index_evaluates).1
  case indexKeyType => exact mismatch (matchesKey.agrees actual_type)
  case indexDefaultUnavailable =>
    exact result.elim absent.excludes_lookup (fun defaulted => not_defaultable defaulted.defaultable)

theorem newArray (len : One h e (.word n) k) (fits : n.val < newArrayLengthLimit) :
    NoFault (Bad h (.newArray elem e) ids path) := by
  intro _ _ bad; cases bad with
  | newArrayLength _ fault => exact len.safe fault
  | newArrayLengthType _ a no _ => cases (len.agrees a).1; exact no trivial
  | newArrayTooLong _ a large => cases (len.agrees a).1; exact (Nat.not_lt_of_ge large) fits

-- Both indexed views and element references test a word after the very same two children.
local macro "indexFaults " bad:ident " using " base:ident key:ident : tactic =>
  `(tactic| (cases $bad:ident <;> expose_names
             all_goals first | exact Compared.safe $base:ident (by assumption) | skip
             all_goals obtain ⟨baseEq, heapEq⟩ := Compared.agrees $base:ident $(Lean.mkIdent `base_evaluates)
                       cases baseEq; cases heapEq
             all_goals first | exact Compared.safe $key:ident (by assumption) | skip
             all_goals obtain ⟨indexEq, heapEq⟩ := Compared.agrees $key:ident $(Lean.mkIdent `index_evaluates)
                       cases indexEq; cases heapEq
             all_goals first | exact $(Lean.mkIdent `not_word) trivial | skip))

theorem arrayIndex (base : One h e v mid) (key : One mid i (.word n) k) (read : ViewReads k v n.val x) :
    NoFault (Bad h (.arrayIndex e i) ids path) := by
  intro _ _ bad; indexFaults bad using base key
  exact read.excludes_outOfBounds out_of_bounds

theorem elementRef (base : One h e (.arrayRef elem loc) mid) (key : One mid i (.word n) k)
    (counted : ViewLength k (.arrayRef elem loc) count) (fits : n.val < count) :
    NoFault (Bad h (.elementRef e i) ids path) := by
  intro _ _ bad; indexFaults bad using base key
  exact counted.array_excludes_outOfBounds fits out_of_bounds

theorem slice {start stop : Option ExpressionId} (base : One h e v mid)
    (bounds : Many mid (start.toList ++ stop.toList) xs k) (length : ViewLength k v n)
    (chosen : SliceBounds n start stop xs lo hi) (ordered : lo ≤ hi) (within : hi ≤ n) :
    NoFault (Bad h (.arraySlice e start stop) ids path) := by
  intro _ _ bad; cases bad <;> expose_names
  case arraySliceBase => exact base.safe fault
  all_goals obtain ⟨rfl, rfl⟩ := base.agrees base_evaluates
  case arraySliceBounds => exact bounds.safe fault
  all_goals obtain ⟨rfl, rfl⟩ := bounds.agrees bounds_evaluate
  case arraySliceBoundType => exact not_word (chosen.word_of_mem member)
  case arraySliceOutOfBounds =>
    cases length.functional counted
    exact chosen.excludes_outOfBounds ordered within (by assumption) out_of_bounds

end Solcore.Prove.Determinism.FaultForms
