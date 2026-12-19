import Solcore.Prove.Determinism.Choices
import Solcore.Prove.Determinism.Storage

/-! Comparing expression rules after their successful children have been compared. -/
namespace Solcore.Prove.Determinism.ExpressionCases

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Expr" => ExpressionEvaluates p c d s env
local notation "Form" => ExpressionFormEvaluates p c d s env
local notation "Args" => ExpressionsEvaluate p c d s env
local notation "Path" => CoercionPathExecutes p c d
local notation "Call" => CallableApplies p c d

theorem descriptor_excludes_form (lookup : Environment.LooksUp env binder loc) (read : Heap.Reads h loc cell)
    (desc : cell.generalized = some g) (raw : Form h (.reference name (.local binder)) ids path v k) : False := by
  cases raw with
  | «local» _ l r empty _ | localEmptyMapping _ l r empty _ _ _ =>
    cases lookup.functional l
    cases read.functional r
    cases empty.symm.trans desc

theorem occurrence (src : sourceOK s) (mem : ContainsExpression s i n)
    (raw : Form h n.form n.requirements n.coercions a mid) (formIH : Agrees (Form h n.form n.requirements n.coercions) a mid)
    (pathIH : Agrees (Path mid n.coercions a) v k) : Agrees (Expr h i) v k := by
  intro _ _ other
  cases other with
  | intro mem' raw' path =>
    cases expression_eq src mem mem'
    obtain ⟨rfl, rfl⟩ := formIH raw'
    exact pathIH path
  | generalizedLocal mem' form _ lookup read desc _ _ _ =>
    cases expression_eq src mem mem'
    rw [form] at raw
    exact (descriptor_excludes_form lookup read desc raw).elim

theorem generalized (laws : SelectionLaws p) (frame : RunFrame p c d s) (hp : heapOK h)
    (mem : ContainsExpression s i n) (form : n.form = .reference name (.local binder))
    (layout : OrdinaryRequirementLayout n.requirements n.coercions ids)
    (lookup : Environment.LooksUp env binder loc) (read : Heap.Reads h loc cell) (desc : cell.generalized = some g)
    (fields : RuntimeContextFields g.definitionContext c)
    (inst : LocalSchemeRuntimeInstantiation c d g.binder n.rawType ids σ produced)
    (pathIH : Agrees (Path h n.coercions (.closure (g.instantiate σ (produced ++ d.applySubstitution σ)))) v k) :
    Agrees (Expr h i) v k := by
  intro _ _ other
  cases other with
  | intro mem' raw _ =>
    cases expression_eq frame.source mem mem'
    rw [form] at raw
    exact (descriptor_excludes_form lookup read desc raw).elim
  | generalizedLocal mem' form' layout' lookup' read' desc' _ inst' path =>
    cases expression_eq frame.source mem mem'
    cases form.symm.trans form'
    cases owned_eq layout layout'
    cases lookup.functional lookup'
    cases read.functional read'
    cases Option.some.inj (desc.symm.trans desc')
    obtain ⟨binderOK, src⟩ := (heapOK_read hp read).2 _ desc
    cases (dictionary_functional frame.ledger inst.produces inst'.produces).2
    rw [laws.generalized frame.dispatch binderOK src fields inst inst'] at pathIH
    exact pathIH path

theorem localValue (l : Environment.LooksUp env binder loc) (r : Heap.Reads h loc cell) (val : cell.value = some v) :
    Agrees (Form h (.reference name (.local binder)) ids path) v h := by
  intro _ _ other
  cases other with
  | «local» _ l' r' _ val' =>
    cases l.functional l'; cases r.functional r'
    exact ⟨Option.some.inj (val.symm.trans val'), rfl⟩
  | localEmptyMapping _ l' r' _ _ empty _ =>
    cases l.functional l'; cases r.functional r'; cases empty.symm.trans val

theorem emptyMapping (l : Environment.LooksUp env binder loc) (r : Heap.Reads h loc cell)
    (ty : cell.type = .mapping kt vt) (empty : cell.value = none)
    (w : Heap.Writes h loc (some (.mapping kt vt [])) k) :
    Agrees (Form h (.reference name (.local binder)) ids path) (.mapping kt vt []) k := by
  intro _ _ other
  cases other with
  | «local» _ l' r' _ val =>
    cases l.functional l'; cases r.functional r'; cases empty.symm.trans val
  | localEmptyMapping _ l' r' _ ty' _ w' =>
    cases l.functional l'; cases r.functional r'; cases ty.symm.trans ty'
    exact ⟨rfl, w.functional w'⟩

theorem strictBinary (layout : OrdinaryRequirementLayout ids path owned)
    (leftIH : Agrees (Expr h left) a mid) (gate : EvaluatesRightOperand op a)
    (rightIH : Agrees (Expr mid right) b opHeap)
    (opIH : Agrees (BinaryOperationApplies p c d opHeap op (operandType? s left) owned a b) v k) :
    Agrees (Form h (.binary left op right) ids path) v k := by
  intro _ _ other
  cases other with
  | binaryShortCircuit _ child short _ =>
    obtain ⟨rfl, _⟩ := leftIH child
    exact (short.excludes_right_operand gate).elim
  | binaryEvaluateRight layout' left' _ right' op' =>
    cases owned_eq layout layout'
    obtain ⟨rfl, rfl⟩ := leftIH left'
    obtain ⟨rfl, rfl⟩ := rightIH right'
    exact opIH op'

theorem indirect {metadata : IndirectCallResolution} (fnIH : Agrees (Expr h callee) fn fnHeap) (argsIH : Agrees (Args fnHeap args) vals argsHeap)
    (pack : ValuesPack vals packed) (pathIH : Agrees (Path argsHeap metadata.argumentCoercions packed) converted convHeap)
    (unpack : ValuesPack applied converted) (arity : applied.length = metadata.argumentCount)
    (callIH : ∀ {inv}, Agrees (Call inv convHeap fn applied) v k) :
    Agrees (Form h (.call callee args (.indirect metadata)) ids path) v k := by
  intro _ _ other
  cases other with
  | indirectCall _ fn' args' pack' path' unpack' _ arity' call =>
    obtain ⟨rfl, rfl⟩ := fnIH fn'
    obtain ⟨rfl, rfl⟩ := argsIH args'
    cases pack.functional pack'
    obtain ⟨rfl, rfl⟩ := pathIH path'
    cases ValuesPack.injective_of_length_eq unpack unpack' (arity.trans arity'.symm)
    exact callIH call

theorem methodCall (catalog : ComparisonCatalog p) (laws : SelectionLaws p) (frame : DispatchFrame p c d)
    (layout : OrdinaryRequirementLayout ids path owned) (argsIH : Agrees (Args h args) vs mid)
    (sel : MethodSelected p c d name method tys owned body dict)
    (bodyIH : Agrees (BodyInvokes p body dict mid vs) v k) :
    Agrees (Form h (.methodCall trait method tys args) ids path) v k := by
  intro _ _ other
  cases other with
  | methodCall layout' args' sel' body' =>
    cases owned_eq layout layout'
    cases method_trait_eq catalog frame.ledger sel sel'
    obtain ⟨rfl, rfl⟩ := laws.method frame sel sel'
    obtain ⟨rfl, rfl⟩ := argsIH args'
    exact bodyIH body'

theorem signed_eq (a : SignedLiteralDenotes lit n z) (b : SignedLiteralDenotes lit n z') : z = z' := by
  cases a <;> cases b <;> first | rfl | exact (NegativeLiteralDenotes.not_numeric (by assumption) (by assumption)).elim

theorem literalBuiltin (a : ResolvedIntegerLiteralConstructs c lit res v) :
    Agrees (Form h (.fromIntegerLiteral lit res) ids path) v h := by
  intro _ _ other
  cases other with
  | fromIntegerLiteralBuiltin _ b => exact ⟨a.functional b, rfl⟩
  | fromIntegerLiteralMethod _ _ guard _ _ _ => exact (guard a.valid.target_supported).elim
  | fromIntegerLiteralConstant _ guard _ _ => exact (guard a.valid.target_supported).elim

theorem literalMethod (laws : SelectionLaws p) (frame : DispatchFrame p c d) (meaning : SignedLiteralDenotes lit res.rawValue z)
    (guard : ¬ res.targetType.IntegerLiteralCarrier) (runtime : res.constant = none)
    (sel : FromIntegerMethodSelected p c d res.requirement res.targetType body dict)
    (bodyIH : Agrees (BodyInvokes p body dict h [.integer z]) v k) :
    Agrees (Form h (.fromIntegerLiteral lit res) ids path) v k := by
  intro _ _ other
  cases other with
  | fromIntegerLiteralBuiltin _ a => exact (guard a.valid.target_supported).elim
  | fromIntegerLiteralMethod _ meaning' _ _ sel' body' =>
    cases signed_eq meaning meaning'
    obtain ⟨rfl, rfl⟩ := laws.fromInteger frame guard sel sel'
    exact bodyIH body'
  | fromIntegerLiteralConstant _ _ constant_eq _ => rw [runtime] at constant_eq; cases constant_eq

/-- A literal with a constant gives that constant, with the heap unchanged. -/
theorem literalConstant {constant : ConstantValue} (guard : ¬ res.targetType.IntegerLiteralCarrier)
    (constant_eq : res.constant = some constant) :
    Agrees (Form h (.fromIntegerLiteral lit res) ids path) constant.toValue h := by
  intro _ _ other
  cases other with
  | fromIntegerLiteralBuiltin _ a => exact (guard a.valid.target_supported).elim
  | fromIntegerLiteralMethod _ _ _ runtime _ _ => rw [constant_eq] at runtime; cases runtime
  | fromIntegerLiteralConstant _ _ constant_eq' _ =>
    rw [constant_eq] at constant_eq'
    cases constant_eq'
    exact ⟨rfl, rfl⟩

/-- `Int.fromInteger` at a builtin integer type gives the builtin's conversion of its argument's
integer. -/
theorem fromIntegerBuiltin (argIH : Agrees (Expr h argument) (.integer z) k)
    (converts : integerConversion? target z = some v) :
    Agrees (Form h (.fromInteger argument target) ids path) v k := by
  intro _ _ other
  cases other with
  | fromIntegerBuiltin _ a _ converts' =>
    obtain ⟨same, rfl⟩ := argIH a
    cases same
    rw [converts] at converts'
    cases converts'
    exact ⟨rfl, rfl⟩
  | fromIntegerMethod _ _ guard _ _ => exact (guard (integerConversion?_carrier converts)).elim

/-- At another type, it gives the selected `fromInteger`'s result on its argument's integer. -/
theorem fromIntegerMethod (laws : SelectionLaws p) (frame : DispatchFrame p c d)
    (argIH : Agrees (Expr h argument) (.integer z) mid)
    (guard : ¬ target.IntegerLiteralCarrier)
    (sel : FromIntegerMethodSelected p c d requirement target body dict)
    (layout : OrdinaryRequirementLayout ids path [requirement])
    (bodyIH : Agrees (BodyInvokes p body dict mid [.integer z]) v k) :
    Agrees (Form h (.fromInteger argument target) ids path) v k := by
  intro _ _ other
  cases other with
  | fromIntegerBuiltin _ _ _ converts => exact (guard (integerConversion?_carrier converts)).elim
  | fromIntegerMethod layout' a _ sel' body' =>
    cases owned_eq layout layout'
    obtain ⟨same, rfl⟩ := argIH a
    cases same
    obtain ⟨rfl, rfl⟩ := laws.fromInteger frame guard sel sel'
    exact bodyIH body'

/-- Both mapping rules evaluate the same base and key. Extra key-typing premises are irrelevant here. -/
theorem index (baseIH : Agrees (Expr h base) (.mapping kt vt entries) mid) (keyIH : Agrees (Expr mid i) key k)
    (found : MappingLookup key entries v ∨ MappingAbsent key entries ∧ DefaultValue vt v) :
    Agrees (Form h (.index base i) ids path) v k := by
  intro _ _ other
  cases other <;> expose_names <;>
    (obtain ⟨eq, rfl⟩ := baseIH base_evaluates; cases eq; obtain ⟨rfl, rfl⟩ := keyIH index_evaluates)
  case indexFound =>
    rcases found with look | ⟨absent, _⟩
    · exact ⟨look.functional lookup, rfl⟩
    · exact (absent.excludes_lookup lookup).elim
  case indexDefault =>
    rcases found with look | ⟨_, deflt⟩
    · exact (absent.excludes_lookup look).elim
    · exact ⟨deflt.functional defaulted, rfl⟩

end Solcore.Prove.Determinism.ExpressionCases
