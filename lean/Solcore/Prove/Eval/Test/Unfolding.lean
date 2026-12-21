import Solcore.Prove.Eval

/-!
# Test: a judgment proved by unfolding the evaluator

A typed source written by hand, and two theorems that conclude `ExpressionEvaluates` for it
by `simp` with the evaluator's unfolding equations and the kernel checks them. Program,
context and source are constants; what the evaluator looks up or tests on them is a fact
proved by `rfl`, as a loader would state it. `choice_evaluates` holds for every heap, and
`successor_evaluates` for every heap whose first cell holds a word: neither can be found by
running the evaluator.

The source is `if 7 < 5 then 0x01 else (7, 0x01)` over two resolved literals, and `x + 0x01`
over a local.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Unfolding

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The program -/

def owner : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"unfolding", by decide⟩], by decide⟩⟩, 0⟩

def span : Syntax.SourceSpan :=
  { source := { origin := .main, path := "unfolding.sol" }, startByte := 0, endByte := 0 }

def expression (index : Nat) : ExpressionId := ⟨⟨owner, index⟩⟩

def signatures : ProgramSignatures :=
  { functions := [], implRules := [], traits := [], implementations := [], dataTypes := [],
    contracts := [] }

def program : SourceSemantics.Program := { signatures, functions := [], methods := [] }

/-- The requirement of a literal at Word: the builtin `Int` at Word, by its builtin rule. -/
def wordRequirement (index : Nat) : SolvedRequirement :=
  { id := ⟨index⟩
    predicate := ProgramSignatures.builtinIntPredicate .word
    evidence := .implementation
      (.byImpl (ProgramSignatures.builtinIntPredicate .word) (.builtin .intWord) []) }

def context : SourceSemantics.Context :=
  { Context.ofSignatures signatures with
    solvedRequirements := [wordRequirement 0, wordRequirement 1] }

def x : Resolved.LocalId := ⟨owner, 0⟩

def seven : ExpressionNode :=
  { id := expression 0, span, type := .word
    form := .integerLiteral (.decimal "7") ⟨7, .word, ⟨0⟩, none⟩, requirements := [⟨0⟩] }

def five : ExpressionNode :=
  { id := expression 1, span, type := .word
    form := .integerLiteral (.decimal "5") ⟨5, .word, ⟨1⟩, none⟩, requirements := [⟨1⟩] }

def less : ExpressionNode :=
  { id := expression 2, span, type := .bool
    form := .binary (expression 0) .less (expression 1) }

def one : ExpressionNode :=
  { id := expression 3, span, type := .word, form := .literal (.hexadecimal "0x01") }

def pair : ExpressionNode :=
  { id := expression 4, span, type := .product .word .word
    form := .tuple [expression 0, expression 3] }

def choice : ExpressionNode :=
  { id := expression 5, span, type := .product .word .word
    form := .conditional (expression 2) (expression 3) (expression 4) }

def reference : ExpressionNode :=
  { id := expression 6, span, type := .word, form := .reference "x" (.local x) }

def successor : ExpressionNode :=
  { id := expression 7, span, type := .word
    form := .binary (expression 6) .add (expression 3) }

def source : TypedSource :=
  { owner, inputs := [], roots := []
    nodes := [.expression seven, .expression five, .expression less, .expression one,
      .expression pair, .expression choice, .expression reference, .expression successor] }

/-- The frame of the source under an environment. -/
abbrev frame (environment : Environment) : Frame := ⟨program, context, [], source, environment⟩

/-! ## The facts of the program, by `rfl` -/

theorem lookup_seven : source.lookupExpression? (expression 0) = some seven := rfl
theorem lookup_five : source.lookupExpression? (expression 1) = some five := rfl
theorem lookup_less : source.lookupExpression? (expression 2) = some less := rfl
theorem lookup_one : source.lookupExpression? (expression 3) = some one := rfl
theorem lookup_pair : source.lookupExpression? (expression 4) = some pair := rfl
theorem lookup_choice : source.lookupExpression? (expression 5) = some choice := rfl
theorem lookup_reference : source.lookupExpression? (expression 6) = some reference := rfl
theorem lookup_successor : source.lookupExpression? (expression 7) = some successor := rfl

theorem proves_zero :
    requirementProves context ⟨0⟩ (ProgramSignatures.builtinIntPredicate .word) = true := by rfl

theorem proves_one :
    requirementProves context ⟨1⟩ (ProgramSignatures.builtinIntPredicate .word) = true := by rfl

theorem seven_value :
    integerLiteralValue? (.decimal "7") ⟨7, .word, ⟨0⟩, none⟩ =
      some (.word (Core.Word.ofNatModulo 7)) := rfl

theorem five_value :
    integerLiteralValue? (.decimal "5") ⟨5, .word, ⟨1⟩, none⟩ =
      some (.word (Core.Word.ofNatModulo 5)) := rfl

theorem one_value :
    literalValue? (.hexadecimal "0x01") = some (.word (Core.Word.ofNatModulo 1)) := rfl

theorem less_value :
    binaryValue? (some .word) .less (.word (Core.Word.ofNatModulo 7))
      (.word (Core.Word.ofNatModulo 5)) = some (.bool false) := rfl

/-- A law of an operator at a type. Rewriting with it is some four times faster than
unfolding `binaryValue?` down to the operator's arm. -/
theorem word_add (left right : Core.Word) :
    binaryValue? (some .word) .add (.word left) (.word right) = some (.word (left.add right)) :=
  rfl

/-! ## The judgments -/

/-- `if 7 < 5 then 0x01 else (7, 0x01)` evaluates to `(7, 1)` from every heap and under
every environment, and leaves the heap as it was. -/
theorem choice_evaluates (environment : Environment) (heap : Heap) :
    ExpressionEvaluates program context [] source environment heap (expression 5)
      (.product (.word (Core.Word.ofNatModulo 7)) (.word (Core.Word.ofNatModulo 1))) heap := by
  apply evalExpression_evaluates (frame := frame environment)
  simp [evalExpression_of_lookup lookup_seven,
    evalExpression_of_lookup lookup_five,
    evalExpression_of_lookup lookup_less,
    evalExpression_of_lookup lookup_one,
    evalExpression_of_lookup lookup_pair,
    evalExpression_of_lookup lookup_choice,
    evalForm_literal, evalForm_integerLiteral, evalForm_tuple, evalForm_binary,
    evalForm_conditional, evalExpressions_nil, evalExpressions_cons, evalIntegerLiteral,
    evalCoercions, shortCircuit?, evaluatesRight, applyBinary, packValues, operandType?,
    lookup_seven,
    seven, five, less, one, pair, choice, ownedRequirements?, coercionRequirementIds,
    proves_zero, proves_one, seven_value, five_value, one_value, less_value, require_some,
    test_true, EvalM.returns_pure]

/-- `x + 0x01` evaluates to the word of `x` plus one from every heap in which the cell of
`x` holds a word, and leaves the heap as it was. -/
theorem successor_evaluates (heap : Heap) (value : Core.Word)
    (cell : readCell? heap ⟨0⟩ = some { type := .word, value := some (.word value) }) :
    ExpressionEvaluates program context [] source [(x, ⟨0⟩)] heap (expression 7)
      (.word (value.add (Core.Word.ofNatModulo 1))) heap := by
  apply evalExpression_evaluates (frame := frame [(x, ⟨0⟩)])
  simp [evalExpression_of_lookup lookup_one,
    evalExpression_of_lookup lookup_reference,
    evalExpression_of_lookup lookup_successor,
    evalForm_literal, evalForm_reference, evalForm_binary, evalReference, evalLocal,
    evalCoercions, shortCircuit?, evaluatesRight, applyBinary, lookupLocal?, operandType?,
    lookup_reference, reference, successor, one, ownedRequirements?, coercionRequirementIds,
    one_value, cell, word_add, require_some, test_true, EvalM.returns_iff_outcome,
    EvalM.outcome_bind, EvalM.outcome_pure, EvalM.outcome_get]

/-- Concatenate symbolic operands at the heap left by the second operand. -/
example (f : Frame) (left right : ExpressionId) (a b : Evm.Bytes) (h m k : Heap)
    (first : (evalExpression f left).outcome h = some (.ok (.string a), m))
    (second : (evalExpression f right).outcome m = some (.ok (.string b), k)) :
    (evalForm f [] (.stringPrim .concat [left, right])).outcome h =
      some (.ok (.string (a ++ b)), k) := by
  simp [evalForm_stringPrim, evalExpressions_nil, evalExpressions_cons, test_true,
    EvalM.outcome_bind, EvalM.outcome_pure, first, second, applyStringPrim_concat]

/-- No operand runs when the primitive owns a requirement. -/
example (f : Frame) (req : RequirementId) (op : StringPrim) (args : List ExpressionId) (h : Heap) :
    (evalForm f [req] (.stringPrim op args)).outcome h =
      some (.error (.refused (.failed "requirement layout")), h) := by
  simp [evalForm_stringPrim, test_false, EvalM.outcome_bind, EvalM.outcome_refuse]

end Solcore.Prove.Eval.Test.Unfolding
