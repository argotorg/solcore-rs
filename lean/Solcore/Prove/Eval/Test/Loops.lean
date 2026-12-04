import Solcore.Prove.Eval

/-!
# Test: a loop proved by unfolding the evaluator

A function written by hand as a loader would give it, and a theorem about its body for every
heap and every word `n`, so for a number of rounds that is not known:

```
function summed(n: word) returns (word) {
  let acc = 0;
  for (let i = 0; i < n; i = i + 1) { acc = acc + i; }
  return acc;
}
```

The loop is proved by induction on the rounds that are left. One round is `evalLoop_round`
and `simp` with the unfolding equations; the loop that the round ends in is rewritten by the
induction hypothesis. The body has no `let`, so a round writes the cells of `acc` and `i` and
allocates none: the heap after the loop has the three cells that the heap before it has.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Loops

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The program -/

def summedId : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"loops", by decide⟩], by decide⟩⟩, 0⟩

def span : Syntax.SourceSpan :=
  { source := { origin := .main, path := "loops.solc" }, startByte := 0, endByte := 0 }

def summedType : TypeSystem.Ty := .function .word .word

/-- A declaration as the catalog keeps it. The evaluator does not read it. -/
def declaration (name : String) : Syntax.FunctionDecl :=
  { span
    value :=
      { signature :=
          { span, name := ⟨span, name⟩, genericParameters := none, parameters := ⟨span, []⟩
            modifiers := ⟨none, none⟩, returnsClause := none, whereClause := none }
        body := ⟨span, []⟩ } }

def summedSignature : ProgramFunctionSignature :=
  { id := summedId, name := "summed"
    parameters := [⟨"n", .word, false⟩]
    returnTypes := [.word], returnComptime := false
    scheme := { parameters := [], predicates := [], body := summedType }
    source := declaration "summed" }

def signatures : ProgramSignatures :=
  { functions := [summedSignature], implRules := [], traits := [], implementations := [],
    dataTypes := [], contracts := [] }

def binder (index : Nat) (name : String) : TypedBinder :=
  { id := ⟨summedId, index⟩, name, scheme := .mono .word }

theorem binder_id (index : Nat) (name : String) : (binder index name).id = ⟨summedId, index⟩ :=
  rfl

theorem binder_type (index : Nat) (name : String) : (binder index name).scheme.body = .word :=
  rfl

def expression (index : Nat) : ExpressionId := ⟨⟨summedId, index⟩⟩

def statement (index : Nat) : StatementId := ⟨⟨summedId, index⟩⟩

/-- A reference to the local of this index. -/
def reference (index : Nat) (name : String) (binderIndex : Nat) : ExpressionNode :=
  { id := expression index, span, type := .word
    form := .reference name (.local ⟨summedId, binderIndex⟩) }

def literal (index : Nat) (spelling : String) : ExpressionNode :=
  { id := expression index, span, type := .word, form := .literal (.decimal spelling) }

/-- An assignment of an expression to the local of this index. -/
def assignment (binderIndex : Nat) : AssignmentResolution :=
  { target := { root := ⟨summedId, binderIndex⟩, projections := [], type := .word } }

def accInitial : ExpressionNode := literal 0 "0"

def letAcc : StatementNode :=
  { id := statement 1, span, type := .unit
    form := .letDecl (binder 1 "acc") (some (expression 0)) }

def iInitial : ExpressionNode := literal 2 "0"

def conditionI : ExpressionNode := reference 3 "i" 2

def conditionN : ExpressionNode := reference 4 "n" 0

def condition : ExpressionNode :=
  { id := expression 5, span, type := .bool
    form := .binary (expression 3) .less (expression 4) }

def postI : ExpressionNode := reference 6 "i" 2

def postOne : ExpressionNode := literal 7 "1"

def postSum : ExpressionNode :=
  { id := expression 8, span, type := .word
    form := .binary (expression 6) .add (expression 7) }

def bodyAcc : ExpressionNode := reference 9 "acc" 1

def bodyI : ExpressionNode := reference 10 "i" 2

def bodySum : ExpressionNode :=
  { id := expression 11, span, type := .word
    form := .binary (expression 9) .add (expression 10) }

def assignAcc : StatementNode :=
  { id := statement 12, span, type := .unit
    form := .assignValue (assignment 1) .equal (expression 11) }

/-- The post items of the loop's header: `i = i + 1`. -/
abbrev postItems : List ForItemForm := [.assignValue (assignment 2) .equal (expression 8)]

/-- The loop's body: `acc = acc + i;`. -/
abbrev loopBody : List StatementId := [statement 12]

def forLoop : StatementNode :=
  { id := statement 13, span, type := .unit
    form := .forLoop [.letDecl (binder 2 "i") (some (expression 2))] (expression 5) postItems
      loopBody }

def returnedAcc : ExpressionNode := reference 14 "acc" 1

def returnAcc : StatementNode :=
  { id := statement 15, span, type := .word, form := .returnStmt (some (expression 14)) }

def summedSource : TypedSource :=
  { owner := summedId
    inputs := [binder 0 "n"]
    roots := [.statement (statement 1), .statement (statement 13), .statement (statement 15)]
    nodes := [.expression accInitial, .statement letAcc, .expression iInitial,
      .expression conditionI, .expression conditionN, .expression condition,
      .expression postI, .expression postOne, .expression postSum, .expression bodyAcc,
      .expression bodyI, .expression bodySum, .statement assignAcc, .statement forLoop,
      .expression returnedAcc, .statement returnAcc] }

def summedBody : BodyDefinition :=
  { owner := summedId, type := summedType, resultType := .word, solvedRequirements := [],
    source := summedSource }

def summedInstantiation : DeclarationInstantiation :=
  { declaration := summedId, parameterSubstitution := [], type := summedType, predicates := [],
    parameterComptime := [false], returnComptime := false }

def program : SourceSemantics.Program :=
  { signatures, functions := [⟨summedBody⟩], methods := [] }

/-! ## The instance, its contexts and the loop's frame -/

def summedInstance : BodyInstance :=
  functionBodyInstance program ⟨summedBody⟩ summedInstantiation

/-- The context of the body with its parameter. -/
def summedContext : SourceSemantics.Context :=
  summedInstance.context.withLocal ⟨summedId, 0⟩ (.mono .word)

/-- The context after `let acc`. -/
def accContext : SourceSemantics.Context := summedContext.withLocal ⟨summedId, 1⟩ (.mono .word)

/-- The context of the loop, after `let i` in its header. -/
def loopContext : SourceSemantics.Context := accContext.withLocal ⟨summedId, 2⟩ (.mono .word)

/-- The environment of the loop: `i`, `acc` and `n` in the three cells after the heap's own. -/
abbrev loopEnvironment (heap : Heap) : Environment :=
  [(⟨summedId, 2⟩, ⟨heap.cells.length + 2⟩), (⟨summedId, 1⟩, ⟨heap.cells.length + 1⟩),
    (⟨summedId, 0⟩, ⟨heap.cells.length⟩)]

abbrev loopFrame (heap : Heap) : Frame :=
  ⟨program, loopContext, [], summedSource, loopEnvironment heap⟩

/-- The heap of the loop: the cells of `n`, `acc` and `i` after the heap's own. -/
abbrev loopHeap (heap : Heap) (n acc i : Core.Word) : Heap :=
  { heap with cells := heap.cells ++
      [{ type := .word, value := some (.word n) }, { type := .word, value := some (.word acc) },
        { type := .word, value := some (.word i) }] }

/-! ## The facts of the program, by `rfl` -/

theorem summed_source : summedInstance.source = summedSource := rfl
theorem summed_result : summedInstance.resultType = .word := rfl
theorem summed_covers : evidenceCovers summedInstance.context [] = true := rfl
theorem summed_roots :
    statementRoots? summedSource.roots = some [statement 1, statement 13, statement 15] := rfl
theorem summed_parameters : summedSource.inputs = [binder 0 "n"] := rfl
theorem summed_inputs :
    extendBinders? summedSource.owner summedInstance.context summedSource.inputs =
      some summedContext := rfl

theorem lookup_accInitial : summedSource.lookupExpression? (expression 0) = some accInitial :=
  rfl
theorem lookup_letAcc : summedSource.lookupStatement? (statement 1) = some letAcc := rfl
theorem lookup_iInitial : summedSource.lookupExpression? (expression 2) = some iInitial := rfl
theorem lookup_conditionI : summedSource.lookupExpression? (expression 3) = some conditionI :=
  rfl
theorem lookup_conditionN : summedSource.lookupExpression? (expression 4) = some conditionN :=
  rfl
theorem lookup_condition : summedSource.lookupExpression? (expression 5) = some condition := rfl
theorem lookup_postI : summedSource.lookupExpression? (expression 6) = some postI := rfl
theorem lookup_postOne : summedSource.lookupExpression? (expression 7) = some postOne := rfl
theorem lookup_postSum : summedSource.lookupExpression? (expression 8) = some postSum := rfl
theorem lookup_bodyAcc : summedSource.lookupExpression? (expression 9) = some bodyAcc := rfl
theorem lookup_bodyI : summedSource.lookupExpression? (expression 10) = some bodyI := rfl
theorem lookup_bodySum : summedSource.lookupExpression? (expression 11) = some bodySum := rfl
theorem lookup_assignAcc : summedSource.lookupStatement? (statement 12) = some assignAcc := rfl
theorem lookup_forLoop : summedSource.lookupStatement? (statement 13) = some forLoop := rfl
theorem lookup_returnedAcc :
    summedSource.lookupExpression? (expression 14) = some returnedAcc := rfl
theorem lookup_returnAcc : summedSource.lookupStatement? (statement 15) = some returnAcc := rfl

theorem acc_extends :
    extendBinder? summedSource.owner summedContext (binder 1 "acc") = some accContext := rfl
theorem i_extends :
    extendBinder? summedSource.owner accContext (binder 2 "i") = some loopContext := rfl

/-! ## Laws -/

theorem literal_zero : literalValue? (.decimal "0") = some (.word Core.Word.zero) := rfl

theorem literal_one : literalValue? (.decimal "1") = some (.word (Core.Word.ofNatModulo 1)) :=
  rfl

theorem word_less (left right : Core.Word) :
    binaryValue? (some .word) .less (.word left) (.word right) =
      some (.bool (decide (left < right))) := rfl

theorem word_add (left right : Core.Word) :
    binaryValue? (some .word) .add (.word left) (.word right) =
      some (.word (left.add right)) := rfl

/-- Below `n`, the next word is one more. -/
theorem next_val {i n : Core.Word} (less : i < n) :
    (i.add (Core.Word.ofNatModulo 1)).val = i.val + 1 := by
  have bound : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) n.isLt
  simp only [Core.Word.add, Core.Word.ofNatModulo, Fin.val_add]
  rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt bound]

/-! ## The equations of the evaluator, and the facts of the function -/

/-- `simp` with the equations that do not depend on the program, with the facts of `summed`
and with the facts given. -/
local macro "unfold_summed" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [evalForm_reference, evalForm_binary, evalForm_literal, evalReference,
    evalLocal, evalCoercions, evalStatementForm_returnValue, evalStatementForm_assign,
    evalStatementForm_forLoop, evalStatementForm_letInitialized acc_extends,
    evalStatements_nil, evalStatements_cons, evalFunctionStatements_cons, evalForItems_nil,
    evalForItems_cons, evalForItem_assign, evalForItem_letInitialized i_extends, resolveLocal,
    writeLocal, rootInitial?, lookupLocal?, shortCircuit?, evaluatesRight, applyBinary,
    operandType?, ownedRequirements?, coercionRequirementIds, extendBinders?, allocateBinders,
    allocate, allocateCell, leave, restoreControl, binder_id, binder_type, readCell?_fresh,
    readCell?_fresh_zero, writeValue?_fresh, word_less, word_add, literal_zero, literal_one,
    require_some, test_true, EvalM.outcome_bind, EvalM.outcome_pure, EvalM.outcome_get,
    EvalM.outcome_set, EvalM.outcome_fault, summed_source, summed_parameters,
    evalFunctionStatements_last lookup_returnAcc, evalStatement_of_lookup lookup_letAcc,
    evalStatement_of_lookup lookup_assignAcc, evalStatement_of_lookup lookup_forLoop,
    evalStatement_of_lookup lookup_returnAcc, evalExpression_of_lookup lookup_accInitial,
    evalExpression_of_lookup lookup_iInitial, evalExpression_of_lookup lookup_conditionI,
    evalExpression_of_lookup lookup_conditionN, evalExpression_of_lookup lookup_condition,
    evalExpression_of_lookup lookup_postI, evalExpression_of_lookup lookup_postOne,
    evalExpression_of_lookup lookup_postSum, evalExpression_of_lookup lookup_bodyAcc,
    evalExpression_of_lookup lookup_bodyI, evalExpression_of_lookup lookup_bodySum,
    evalExpression_of_lookup lookup_returnedAcc, lookup_conditionI, lookup_postI,
    lookup_bodyAcc, accInitial, letAcc, iInitial, conditionI, conditionN, condition, postI,
    postOne, postSum, bodyAcc, bodyI, bodySum, assignAcc, forLoop, returnedAcc, returnAcc,
    reference, literal, assignment, $facts,*])

/-! ## The loop -/

/-- The words in `acc` and `i` after the loop, round by round. -/
def rounds (n : Core.Word) : Nat → Core.Word → Core.Word → Core.Word × Core.Word
  | 0, acc, i => (acc, i)
  | left + 1, acc, i =>
      if i < n then rounds n left (acc.add i) (i.add (Core.Word.ofNatModulo 1)) else (acc, i)

/-- The loop from any `acc` and `i`, for a number of rounds that covers what is left to `n`:
it falls through, with what `rounds` gives in the cells of `acc` and `i`. -/
theorem loop_outcome (heap : Heap) (n : Core.Word) :
    ∀ (left : Nat) (acc i : Core.Word), n.val - i.val ≤ left →
      (evalLoop (loopFrame heap) (expression 5) postItems loopBody).outcome
          (loopHeap heap n acc i) =
        some (.ok (loopContext, .fallthrough (loopEnvironment heap)),
          loopHeap heap n (rounds n left acc i).1 (rounds n left acc i).2) := by
  intro left
  induction left with
  | zero =>
      intro acc i covered
      have notLess : ¬ i < n := fun less => by
        have : i.val < n.val := less
        omega
      rw [evalLoop_round]
      unfold_summed [notLess, rounds]
  | succ left ih =>
      intro acc i covered
      by_cases less : i < n
      · have next := next_val less
        have : i.val < n.val := less
        rw [evalLoop_round]
        unfold_summed [less, rounds, ih (acc.add i) (i.add (Core.Word.ofNatModulo 1)) (by omega)]
      · rw [evalLoop_round]
        unfold_summed [less, rounds]

/-! ## `summed` -/

/-- What `summed` returns: `acc` after the rounds from zero. -/
def sumBelow (n : Core.Word) : Core.Word := (rounds n n.val Core.Word.zero Core.Word.zero).1

/-- `summed` returns `sumBelow n` and leaves three cells: `n`, `acc` and `i` as the loop left
them. -/
theorem summed_outcome (heap : Heap) (n : Core.Word) :
    (invokeBody program summedInstance [] [.word n]).outcome heap =
      some (.ok (.word (sumBelow n)),
        loopHeap heap n (sumBelow n) (rounds n n.val Core.Word.zero Core.Word.zero).2) := by
  unfold_summed [invokeBody_of_facts summed_covers (summed_source ▸ summed_roots)
      (summed_source ▸ summed_inputs),
    loop_outcome heap n n.val Core.Word.zero Core.Word.zero (Nat.sub_le _ _), sumBelow]

/-- The judgment of the semantics: the body of `summed` returns `sumBelow n`. -/
theorem summed_returns (heap : Heap) (n : Core.Word) :
    BodyInvokes program summedInstance [] heap [.word n] (.word (sumBelow n))
      (loopHeap heap n (sumBelow n) (rounds n n.val Core.Word.zero Core.Word.zero).2) :=
  invokeBody_invokes (EvalM.returns_iff_outcome.mpr (summed_outcome heap n))

/-- The rounds as a number: four rounds from zero add `0 + 1 + 2 + 3`. -/
example : sumBelow (Core.Word.ofNatModulo 4) = Core.Word.ofNatModulo 6 := by decide

end Solcore.Prove.Eval.Test.Loops
