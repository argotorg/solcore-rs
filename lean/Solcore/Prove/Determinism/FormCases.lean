import Solcore.Prove.Determinism.ExpressionCases

/-! Left-to-right form prefixes and the storage operations that follow them. -/
namespace Solcore.Prove.Determinism.ExpressionCases

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local notation "Expr" => ExpressionEvaluates p c d s env
local notation "Form" => ExpressionFormEvaluates p c d s env
local notation "Args" => ExpressionsEvaluate p c d s env
local notation "Call" => CallableApplies p c d

local macro "align " ih:ident " with " other:ident : tactic =>
  `(tactic| (obtain ⟨valuesEq, heapsEq⟩ := $ih:ident $other:ident; cases valuesEq; cases heapsEq))

theorem declaration (ledger : RequirementIdsUnique c) (layout : OrdinaryRequirementLayout ids path owned)
    (prod : RequirementsProduceEnvironment c d owned inst.predicates dict) :
    Agrees (Form h (.reference name (.declaration inst)) ids path) (.global ⟨inst, dict⟩) h := by
  intro _ _ other
  cases other with
  | declaration layout' _ prod' =>
    cases owned_eq layout layout'; cases (dictionary_functional ledger prod prod').2; exact ⟨rfl, rfl⟩

theorem stringPrim (children : Agrees (Args h args) vs mid) (applies : Dynamic.StringPrim.Applies op vs mid v k) :
    Agrees (Form h (.stringPrim op args) ids path) v k := by
  intro _ _ other
  cases other with
  | stringPrim _ children' applies' =>
    align children with children'
    exact applies.functional applies'

theorem unary {index : ExpressionId} (layout : OrdinaryRequirementLayout ids path owned) (operand : Agrees (Expr h index) x mid)
    (opIH : Agrees (UnaryOperationApplies p c d mid op (operandType? s index) owned x) v k) :
    Agrees (Form h (.unary op index) ids path) v k := by
  intro _ _ other
  cases other with | unary layout' child apply => cases owned_eq layout layout'; align operand with child; exact opIH apply

theorem conditional (testIH : Agrees (Expr h condId) (.bool flag) mid)
    (ih : Agrees (Expr mid (if flag then yes else no)) v k) :
    Agrees (Form h (.conditional condId yes no) ids path) v k := by
  intro _ _ other
  cases other with
  | conditionalTrue _ test child | conditionalFalse _ test child => align testIH with test; exact ih child

theorem direct (laws : SelectionLaws p) (frame : DispatchFrame p c d) (valid : SourceSemantics.DeclarationInstantiation.Valid c i)
    (layout : directLayoutOK i.predicates ids path)
    (argsIH : Agrees (Args h args) vs mid) (prod : DirectCallProducesEvidence c d ids path i.predicates dict)
    (callIH : Agrees (Call dict mid (.global ⟨i, dict⟩) vs) v k) :
    Agrees (Form h (.call callee args (.declaration i)) ids path) v k := by
  intro _ _ other
  cases other with
  | directCall _ _ _ _ _ args' prod' call =>
    align argsIH with args'; cases laws.direct frame valid layout prod prod'; exact callIH call

theorem newArray (lenIH : Agrees (Expr h len) (.word count) mid) (zero : NewArrayDefault mid elem v defaulted)
    (alloc : Heap.Allocates defaulted (.arrayObject elem) (some (.arrayObject elem (List.replicate count.val v))) loc k) :
    Agrees (Form h (.newArray elem len) ids path) (.arrayRef elem loc) k := by
  intro _ _ other
  cases other with
  | newArray _ len' _ zero' alloc' =>
    align lenIH with len'; obtain ⟨rfl, rfl⟩ := zero.functional zero'
    obtain ⟨rfl, rfl⟩ := alloc.functional alloc'; exact ⟨rfl, rfl⟩

theorem length (ih : Agrees (Expr h base) view k) (counted : ViewLength k view count) :
    Agrees (Form h (.arrayLength base) ids path) (.word (Core.Word.ofNatModulo count)) k := by
  intro _ _ other
  cases other with | arrayLength _ base' count' => align ih with base'; cases counted.functional count'; exact ⟨rfl, rfl⟩

theorem arrayIndex (baseIH : Agrees (Expr h base) view mid) (keyIH : Agrees (Expr mid i) (.word pos) k)
    (read : ViewReads k view pos.val v) : Agrees (Form h (.arrayIndex base i) ids path) v k := by
  intro _ _ other
  cases other with | arrayIndex _ b i' r => align baseIH with b; align keyIH with i'; exact ⟨read.functional r, rfl⟩

theorem arrayLiteral (ih : Agrees (Args h elems) vs mid) (a : Heap.Allocates mid (.arrayObject ty) (some (.arrayObject ty vs)) loc k) :
    Agrees (Form h (.arrayLiteral ty elems) ids path) (.arrayRef ty loc) k := by
  intro _ _ other
  cases other with | arrayLiteral _ args a' => align ih with args; obtain ⟨rfl, rfl⟩ := a.functional a'; exact ⟨rfl, rfl⟩

theorem slice {start stop : Option ExpressionId} (baseIH : Agrees (Expr h base) view mid)
    (boundsIH : Agrees (Args mid (start.toList ++ stop.toList)) values k)
    (counted : ViewLength k view n) (chosen : SliceBounds n start stop values lo hi) :
    Agrees (Form h (.arraySlice base start stop) ids path) (.arraySlice view lo (hi - lo)) k := by
  intro _ _ other
  cases other with
  | arraySlice _ b bounds count pick _ _ =>
    align baseIH with b; align boundsIH with bounds
    cases counted.functional count; obtain ⟨rfl, rfl⟩ := chosen.functional pick; exact ⟨rfl, rfl⟩

theorem copyArray (ih : Agrees (Expr h base) (.arraySlice view start n) mid)
    (copy : ViewCopies mid (.arraySlice view start n) 0 n vs)
    (alloc : Heap.Allocates mid (.arrayObject elem) (some (.arrayObject elem vs)) loc k) :
    Agrees (Form h (.toArray elem base) ids path) (.arrayRef elem loc) k := by
  intro _ _ other
  cases other with
  | toArray _ b copy' a => align ih with b; cases copy.functional copy'; obtain ⟨rfl, rfl⟩ := alloc.functional a; exact ⟨rfl, rfl⟩

theorem elementRef (baseIH : Agrees (Expr h base) (.arrayRef elem loc) mid)
    (keyIH : Agrees (Expr mid i) (.word pos) k) : Agrees (Form h (.elementRef base i) ids path) (.memref elem loc pos.val) k := by
  intro _ _ other
  cases other with | elementRef _ b i' _ _ => align baseIH with b; align keyIH with i'; exact ⟨rfl, rfl⟩

theorem load (ih : Agrees (Expr h ref) (.memref elem loc pos) k) (read : ViewReads k (.arrayRef elem loc) pos v) :
    Agrees (Form h (.memrefLoad ref) ids path) v k := by
  intro _ _ other
  cases other with | memrefLoad _ child r => align ih with child; exact ⟨read.functional r, rfl⟩

theorem storeValue (refIH : Agrees (Expr h ref) (.memref elem loc pos) mid) (valIH : Agrees (Expr mid rhs) v storeHeap)
    (read : Heap.Reads storeHeap loc cell) (value : cell.value = some (.arrayObject elem xs))
    (replace : ValuesReplaceAt xs pos v ys) (write : Heap.Writes storeHeap loc (some (.arrayObject elem ys)) k) :
    Agrees (Form h (.memrefStore ref rhs) ids path) .unit k := by
  intro _ _ other
  cases other with
  | memrefStore _ a b r current change w =>
    align refIH with a; align valIH with b; cases read.functional r; cases value.symm.trans current
    cases replace.functional change; exact ⟨rfl, write.functional w⟩

end Solcore.Prove.Determinism.ExpressionCases
