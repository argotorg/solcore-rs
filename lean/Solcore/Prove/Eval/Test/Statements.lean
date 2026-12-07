import Solcore.Prove.Eval

/-!
# Test: a function body proved by unfolding the evaluator

Two functions written by hand as a loader would give them, and theorems about the body of
`subject` that conclude `BodyInvokes` and `BodyFaults` by `simp` with the evaluator's
unfolding equations, for every heap and every word:

```
function ratio(x: word, d: word) returns (word) { unchecked { return x / d; } }
function subject(flag: bool, n: word, d: word) returns (word) {
  let y = ratio(n, d);
  match (flag) {
    case true { if (y < n) { return y; } }
    case false { }
  }
  return n;
}
```

The body holds a `let`, a `match`, an `if` and a direct call. `ratio` panics on a zero
divisor, and the fault reaches the top of `subject` through the call and the `let`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Statements

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The program -/

def ratioId : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"statements", by decide⟩], by decide⟩⟩, 0⟩

def subjectId : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"statements", by decide⟩], by decide⟩⟩, 1⟩

def span : Syntax.SourceSpan :=
  { source := { origin := .main, path := "statements.solc" }, startByte := 0, endByte := 0 }

def ratioType : TypeSystem.Ty := .function (.product .word .word) .word

def subjectType : TypeSystem.Ty := .function (.product .bool (.product .word .word)) .word

/-- A declaration as the catalog keeps it. The evaluator does not read it. -/
def declaration (name : String) : Syntax.FunctionDecl :=
  { span
    value :=
      { signature :=
          { span, name := ⟨span, name⟩, genericParameters := none, parameters := ⟨span, []⟩
            modifiers := ⟨none, none⟩, returnsClause := none, whereClause := none }
        body := ⟨span, []⟩ } }

def ratioSignature : ProgramFunctionSignature :=
  { id := ratioId, name := "ratio"
    parameters := [⟨"x", .word, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false
    scheme := { parameters := [], predicates := [], body := ratioType }
    source := declaration "ratio" }

def subjectSignature : ProgramFunctionSignature :=
  { id := subjectId, name := "subject"
    parameters := [⟨"flag", .bool, false⟩, ⟨"n", .word, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false
    scheme := { parameters := [], predicates := [], body := subjectType }
    source := declaration "subject" }

def signatures : ProgramSignatures :=
  { functions := [ratioSignature, subjectSignature], implRules := [], traits := [],
    implementations := [], dataTypes := [], contracts := [] }

def binder (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : TypedBinder :=
  { id := ⟨owner, index⟩, name, scheme := .mono type }

theorem binder_id (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : (binder owner index name type).id = ⟨owner, index⟩ := rfl

theorem binder_type (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : (binder owner index name type).scheme.body = type := rfl

/-! ### `ratio` -/

def ratioExpression (index : Nat) : ExpressionId := ⟨⟨ratioId, index⟩⟩

def ratioStatement (index : Nat) : StatementId := ⟨⟨ratioId, index⟩⟩

def ratioX : ExpressionNode :=
  { id := ratioExpression 0, span, type := .word, form := .reference "x" (.local ⟨ratioId, 0⟩) }

def ratioD : ExpressionNode :=
  { id := ratioExpression 1, span, type := .word, form := .reference "d" (.local ⟨ratioId, 1⟩) }

def ratioQuotient : ExpressionNode :=
  { id := ratioExpression 2, span, type := .word
    form := .binary (ratioExpression 0) .uncheckedDivide (ratioExpression 1) }

def ratioReturn : StatementNode :=
  { id := ratioStatement 3, span, type := .word
    form := .returnStmt (some (ratioExpression 2)) }

def ratioSource : TypedSource :=
  { owner := ratioId
    inputs := [binder ratioId 0 "x" .word, binder ratioId 1 "d" .word]
    roots := [.statement (ratioStatement 3)]
    nodes := [.expression ratioX, .expression ratioD, .expression ratioQuotient,
      .statement ratioReturn] }

def ratioBody : BodyDefinition :=
  { owner := ratioId, type := ratioType, resultType := .word, solvedRequirements := [],
    source := ratioSource }

/-- `ratio` at its own type: it has no type parameter. -/
def ratioInstantiation : DeclarationInstantiation :=
  { declaration := ratioId, parameterSubstitution := [], type := ratioType, predicates := [],
    parameterComptime := [false, false], returnComptime := false }

/-! ### `subject` -/

def subjectExpression (index : Nat) : ExpressionId := ⟨⟨subjectId, index⟩⟩

def subjectStatement (index : Nat) : StatementId := ⟨⟨subjectId, index⟩⟩

def callee : ExpressionNode :=
  { id := subjectExpression 0, span, type := ratioType
    form := .reference "ratio" (.declaration ratioInstantiation) }

def argumentN : ExpressionNode :=
  { id := subjectExpression 1, span, type := .word
    form := .reference "n" (.local ⟨subjectId, 1⟩) }

def argumentD : ExpressionNode :=
  { id := subjectExpression 2, span, type := .word
    form := .reference "d" (.local ⟨subjectId, 2⟩) }

def call : ExpressionNode :=
  { id := subjectExpression 3, span, type := .word
    form := .call (subjectExpression 0) [subjectExpression 1, subjectExpression 2]
      (.declaration ratioInstantiation) }

def letY : StatementNode :=
  { id := subjectStatement 4, span, type := .unit
    form := .letDecl (binder subjectId 3 "y" .word) (some (subjectExpression 3)) }

def scrutinee : ExpressionNode :=
  { id := subjectExpression 5, span, type := .bool
    form := .reference "flag" (.local ⟨subjectId, 0⟩) }

def conditionY : ExpressionNode :=
  { id := subjectExpression 6, span, type := .word
    form := .reference "y" (.local ⟨subjectId, 3⟩) }

def conditionN : ExpressionNode :=
  { id := subjectExpression 7, span, type := .word
    form := .reference "n" (.local ⟨subjectId, 1⟩) }

def condition : ExpressionNode :=
  { id := subjectExpression 8, span, type := .bool
    form := .binary (subjectExpression 6) .less (subjectExpression 7) }

def returnedY : ExpressionNode :=
  { id := subjectExpression 9, span, type := .word
    form := .reference "y" (.local ⟨subjectId, 3⟩) }

def returnY : StatementNode :=
  { id := subjectStatement 10, span, type := .word
    form := .returnStmt (some (subjectExpression 9)) }

def ifLess : StatementNode :=
  { id := subjectStatement 11, span, type := .unit
    form := .ifThen (subjectExpression 8) [subjectStatement 10] none }

def matchCases : List TypedMatchCase :=
  [{ span, body := [subjectStatement 11]
     pattern :=
      { source := .binder span "true", type := .bool, resolution := .boolLiteral true } },
   { span, body := []
     pattern :=
      { source := .binder span "false", type := .bool, resolution := .boolLiteral false } }]

def matchResolution : MatchResolution :=
  { scrutinee := subjectExpression 5, hiddenScrutinee := ⟨subjectId, 4⟩, cases := matchCases,
    defaultBody := none }

def matchFlag : StatementNode :=
  { id := subjectStatement 12, span, type := .unit, form := .matchWith matchResolution }

def returnedN : ExpressionNode :=
  { id := subjectExpression 13, span, type := .word
    form := .reference "n" (.local ⟨subjectId, 1⟩) }

def returnN : StatementNode :=
  { id := subjectStatement 14, span, type := .word
    form := .returnStmt (some (subjectExpression 13)) }

def subjectSource : TypedSource :=
  { owner := subjectId
    inputs := [binder subjectId 0 "flag" .bool, binder subjectId 1 "n" .word,
      binder subjectId 2 "d" .word]
    roots := [.statement (subjectStatement 4), .statement (subjectStatement 12),
      .statement (subjectStatement 14)]
    nodes := [.expression callee, .expression argumentN, .expression argumentD,
      .expression call, .statement letY, .expression scrutinee, .expression conditionY,
      .expression conditionN, .expression condition, .expression returnedY,
      .statement returnY, .statement ifLess, .statement matchFlag, .expression returnedN,
      .statement returnN] }

def subjectBody : BodyDefinition :=
  { owner := subjectId, type := subjectType, resultType := .word, solvedRequirements := [],
    source := subjectSource }

def subjectInstantiation : DeclarationInstantiation :=
  { declaration := subjectId, parameterSubstitution := [], type := subjectType,
    predicates := [], parameterComptime := [false, false, false], returnComptime := false }

def program : SourceSemantics.Program :=
  { signatures, functions := [⟨ratioBody⟩, ⟨subjectBody⟩], methods := [] }

/-! ## The instances, their contexts and frames -/

def ratioInstance : BodyInstance := functionBodyInstance program ⟨ratioBody⟩ ratioInstantiation

def subjectInstance : BodyInstance :=
  functionBodyInstance program ⟨subjectBody⟩ subjectInstantiation

/-- The context of `ratio`'s body with its parameters. -/
def ratioContext : SourceSemantics.Context :=
  ((ratioInstance.context.withLocal ⟨ratioId, 0⟩ (.mono .word)).withLocal ⟨ratioId, 1⟩
    (.mono .word))

/-- The context of `subject`'s body with its parameters. -/
def subjectContext : SourceSemantics.Context :=
  (((subjectInstance.context.withLocal ⟨subjectId, 0⟩ (.mono .bool)).withLocal ⟨subjectId, 1⟩
    (.mono .word)).withLocal ⟨subjectId, 2⟩ (.mono .word))

/-- The context after `let y`. -/
def subjectContextY : SourceSemantics.Context :=
  subjectContext.withLocal ⟨subjectId, 3⟩ (.mono .word)

abbrev ratioFrame (environment : Environment) : Frame :=
  ⟨program, ratioContext, [], ratioSource, environment⟩

abbrev subjectFrame (environment : Environment) : Frame :=
  ⟨program, subjectContext, [], subjectSource, environment⟩

abbrev subjectFrameY (environment : Environment) : Frame :=
  ⟨program, subjectContextY, [], subjectSource, environment⟩

/-! ## The facts of the program, by `rfl` -/

theorem ratio_instance : functionInstance? program ratioInstantiation = some ratioInstance := rfl
theorem ratio_source : ratioInstance.source = ratioSource := rfl
theorem ratio_result : ratioInstance.resultType = .word := rfl
theorem ratio_covers : evidenceCovers ratioInstance.context [] = true := rfl
theorem ratio_roots : statementRoots? ratioSource.roots = some [ratioStatement 3] := rfl
theorem ratio_parameters :
    ratioSource.inputs = [binder ratioId 0 "x" .word, binder ratioId 1 "d" .word] := rfl
theorem ratio_inputs :
    extendBinders? ratioSource.owner ratioInstance.context ratioSource.inputs =
      some ratioContext := rfl

theorem subject_source : subjectInstance.source = subjectSource := rfl
theorem subject_result : subjectInstance.resultType = .word := rfl
theorem subject_covers : evidenceCovers subjectInstance.context [] = true := rfl
theorem subject_roots :
    statementRoots? subjectSource.roots =
      some [subjectStatement 4, subjectStatement 12, subjectStatement 14] := rfl
theorem subject_parameters :
    subjectSource.inputs =
      [binder subjectId 0 "flag" .bool, binder subjectId 1 "n" .word,
        binder subjectId 2 "d" .word] := rfl
theorem subject_inputs :
    extendBinders? subjectSource.owner subjectInstance.context subjectSource.inputs =
      some subjectContext := rfl

theorem lookup_ratioX : ratioSource.lookupExpression? (ratioExpression 0) = some ratioX := rfl
theorem lookup_ratioD : ratioSource.lookupExpression? (ratioExpression 1) = some ratioD := rfl
theorem lookup_ratioQuotient :
    ratioSource.lookupExpression? (ratioExpression 2) = some ratioQuotient := rfl
theorem lookup_ratioReturn :
    ratioSource.lookupStatement? (ratioStatement 3) = some ratioReturn := rfl

theorem lookup_callee : subjectSource.lookupExpression? (subjectExpression 0) = some callee := rfl
theorem lookup_argumentN :
    subjectSource.lookupExpression? (subjectExpression 1) = some argumentN := rfl
theorem lookup_argumentD :
    subjectSource.lookupExpression? (subjectExpression 2) = some argumentD := rfl
theorem lookup_call : subjectSource.lookupExpression? (subjectExpression 3) = some call := rfl
theorem lookup_letY : subjectSource.lookupStatement? (subjectStatement 4) = some letY := rfl
theorem lookup_scrutinee :
    subjectSource.lookupExpression? (subjectExpression 5) = some scrutinee := rfl
theorem lookup_conditionY :
    subjectSource.lookupExpression? (subjectExpression 6) = some conditionY := rfl
theorem lookup_conditionN :
    subjectSource.lookupExpression? (subjectExpression 7) = some conditionN := rfl
theorem lookup_condition :
    subjectSource.lookupExpression? (subjectExpression 8) = some condition := rfl
theorem lookup_returnedY :
    subjectSource.lookupExpression? (subjectExpression 9) = some returnedY := rfl
theorem lookup_returnY :
    subjectSource.lookupStatement? (subjectStatement 10) = some returnY := rfl
theorem lookup_ifLess : subjectSource.lookupStatement? (subjectStatement 11) = some ifLess := rfl
theorem lookup_matchFlag :
    subjectSource.lookupStatement? (subjectStatement 12) = some matchFlag := rfl
theorem lookup_returnedN :
    subjectSource.lookupExpression? (subjectExpression 13) = some returnedN := rfl
theorem lookup_returnN :
    subjectSource.lookupStatement? (subjectStatement 14) = some returnN := rfl

theorem call_direct : directCallee callee ratioInstantiation = true := rfl
theorem call_valid : declarationInstantiationValid subjectContext ratioInstantiation = true := rfl
theorem call_evidence :
    produceEnvironment? subjectContext [] [] ratioInstantiation.predicates = some [] := rfl
theorem subject_instance :
    functionInstance? program subjectInstantiation = some subjectInstance := rfl
theorem match_scrutinee : matchResolution.scrutinee = subjectExpression 5 := rfl
theorem match_cases : matchResolution.cases = matchCases := rfl
theorem match_default : matchResolution.defaultBody = none := rfl
theorem select_true :
    selectCase? subjectContextY (.bool true) matchCases none =
      some (.arm [subjectStatement 11] []) := rfl
theorem select_false :
    selectCase? subjectContextY (.bool false) matchCases none = some (.arm [] []) := rfl
theorem let_extends :
    extendBinder? subjectSource.owner subjectContext (binder subjectId 3 "y" .word) =
      some subjectContextY := rfl

/-! ## Laws -/

theorem unchecked_divide (left right : Core.Word) (nonzero : right ≠ Core.Word.zero) :
    binaryValue? (some .word) .uncheckedDivide (.word left) (.word right) =
      some (.word (left.udiv right)) := by
  simp [binaryValue?, fixedType?, binaryPrimitiveValue?, wordBinaryValue?, nonzero,
    TypeSystem.Ty.word]

theorem unchecked_divide_zero (left : Core.Word) :
    binaryValue? (some .word) .uncheckedDivide (.word left) (.word Core.Word.zero) = none := rfl

theorem unchecked_divide_panics (left : Core.Word) :
    binaryPanic? (some .word) .uncheckedDivide (.word left) (.word Core.Word.zero) =
      some 0x12 := rfl

theorem word_less (left right : Core.Word) :
    binaryValue? (some .word) .less (.word left) (.word right) =
      some (.bool (decide (left < right))) := rfl

/-! ## The equations of the evaluator, and the facts of each function -/

/-- `simp` with the equations that do not depend on the program, and with the facts given. -/
local macro "unfold_evaluator" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [evalForm_reference, evalForm_binary, evalReference, evalLocal, evalCoercions,
    evalExpressions_nil, evalExpressions_cons, evalStatementForm_returnValue,
    evalStatementForm_ifThen, evalStatements_nil, evalStatements_cons,
    evalFunctionStatements_cons, lookupLocal?, shortCircuit?, evaluatesRight, applyBinary,
    operandType?, ownedRequirements?, coercionRequirementIds, extendBinders?, allocateBinders,
    allocate, allocateCell, leave, restoreControl, binder_id, binder_type,
    readCell?_fresh, readCell?_fresh_zero, word_less, require_some, test_true,
    EvalM.outcome_bind, EvalM.outcome_pure, EvalM.outcome_get, EvalM.outcome_set,
    EvalM.outcome_fault, $facts,*])

/-! ## `ratio` -/

/-- `ratio` on a divisor that is not zero returns the quotient, and leaves two cells. -/
theorem ratio_outcome (heap : Heap) (x d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    (invokeBody program ratioInstance [] [.word x, .word d]).outcome heap =
      some (.ok (.word (x.udiv d)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word x) },
             { type := .word, value := some (.word d) }] }) := by
  unfold_evaluator [invokeBody_of_facts ratio_covers (ratio_source ▸ ratio_roots)
      (ratio_source ▸ ratio_inputs), ratio_source, ratio_parameters,
    evalFunctionStatements_last lookup_ratioReturn, evalStatement_of_lookup lookup_ratioReturn,
    evalExpression_of_lookup lookup_ratioX, evalExpression_of_lookup lookup_ratioD,
    evalExpression_of_lookup lookup_ratioQuotient, lookup_ratioX, ratioX, ratioD, ratioQuotient,
    ratioReturn, unchecked_divide _ _ nonzero]

/-- `ratio` on a zero divisor stops with `Panic(0x12)`, at the heap with its two cells. -/
theorem ratio_outcome_zero (heap : Heap) (x : Core.Word) :
    (invokeBody program ratioInstance [] [.word x, .word Core.Word.zero]).outcome heap =
      some (.error (.fault (.panic 0x12)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word x) },
             { type := .word, value := some (.word Core.Word.zero) }] }) := by
  unfold_evaluator [invokeBody_of_facts ratio_covers (ratio_source ▸ ratio_roots)
      (ratio_source ▸ ratio_inputs), ratio_source, ratio_parameters,
    evalFunctionStatements_last lookup_ratioReturn, evalStatement_of_lookup lookup_ratioReturn,
    evalExpression_of_lookup lookup_ratioX, evalExpression_of_lookup lookup_ratioD,
    evalExpression_of_lookup lookup_ratioQuotient, lookup_ratioX, ratioX, ratioD, ratioQuotient,
    ratioReturn, unchecked_divide_zero, unchecked_divide_panics]

/-! ## `subject` -/

/-- The cells that a run of `subject` leaves after the heap's own: its three parameters, the
two of `ratio`, `y` and the hidden scrutinee of the `match`. -/
def subjectCells (flag : Bool) (n d : Core.Word) : List Cell :=
  [{ type := .bool, value := some (.bool flag) }, { type := .word, value := some (.word n) },
    { type := .word, value := some (.word d) }, { type := .word, value := some (.word n) },
    { type := .word, value := some (.word d) },
    { type := .word, value := some (.word (n.udiv d)) },
    { type := .bool, value := some (.bool flag) }]

/-- The facts of `subject` that every run of its body uses. -/
local macro "unfold_subject" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| unfold_evaluator [invokeBody_of_facts subject_covers
      (subject_source ▸ subject_roots) (subject_source ▸ subject_inputs), subject_source,
    subject_parameters, evalFunctionStatements_last lookup_returnN,
    evalStatement_of_lookup lookup_letY, evalStatement_of_lookup lookup_returnY,
    evalStatement_of_lookup lookup_ifLess, evalStatement_of_lookup lookup_matchFlag,
    evalStatement_of_lookup lookup_returnN, evalExpression_of_lookup lookup_argumentN,
    evalExpression_of_lookup lookup_argumentD, evalExpression_of_lookup lookup_call,
    evalExpression_of_lookup lookup_scrutinee, evalExpression_of_lookup lookup_conditionY,
    evalExpression_of_lookup lookup_conditionN, evalExpression_of_lookup lookup_condition,
    evalExpression_of_lookup lookup_returnedY, evalExpression_of_lookup lookup_returnedN,
    evalForm_directCall lookup_callee call_direct call_valid call_evidence ratio_instance,
    evalStatementForm_letInitialized let_extends,
    evalStatementForm_match (resolution := matchResolution) lookup_scrutinee, match_scrutinee,
    match_cases, match_default, select_true, select_false, lookup_conditionY, argumentN,
    argumentD, call, letY, scrutinee, conditionY, conditionN, condition, returnedY, returnY,
    ifLess, matchFlag, returnedN, returnN, subjectCells, $facts,*])

theorem subject_outcome_false (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    (invokeBody program subjectInstance [] [.bool false, .word n, .word d]).outcome heap =
      some (.ok (.word n), { heap with cells := heap.cells ++ subjectCells false n d }) := by
  unfold_subject [ratio_outcome _ _ _ nonzero]

theorem subject_outcome_less (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero)
    (less : n.udiv d < n) :
    (invokeBody program subjectInstance [] [.bool true, .word n, .word d]).outcome heap =
      some (.ok (.word (n.udiv d)),
        { heap with cells := heap.cells ++ subjectCells true n d }) := by
  unfold_subject [ratio_outcome _ _ _ nonzero, less]

theorem subject_outcome_notLess (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero)
    (notLess : ¬ n.udiv d < n) :
    (invokeBody program subjectInstance [] [.bool true, .word n, .word d]).outcome heap =
      some (.ok (.word n), { heap with cells := heap.cells ++ subjectCells true n d }) := by
  unfold_subject [ratio_outcome _ _ _ nonzero, notLess]

theorem subject_outcome_zero (heap : Heap) (flag : Bool) (n : Core.Word) :
    (invokeBody program subjectInstance [] [.bool flag, .word n, .word Core.Word.zero]).outcome
        heap =
      some (.error (.fault (.panic 0x12)),
        { heap with cells := heap.cells ++ (subjectCells flag n Core.Word.zero).take 5 }) := by
  unfold_subject [ratio_outcome_zero]

/-! ## The judgments -/

/-- With `flag` and a quotient below `n`, the body of `subject` returns the quotient: the
`let` binds the direct call's result, the `match` takes the arm of `true`, and the `if`
returns from inside both. -/
theorem subject_returns_quotient (heap : Heap) (n d : Core.Word)
    (nonzero : d ≠ Core.Word.zero) (less : n.udiv d < n) :
    BodyInvokes program subjectInstance [] heap [.bool true, .word n, .word d]
      (.word (n.udiv d)) { heap with cells := heap.cells ++ subjectCells true n d } :=
  invokeBody_invokes (EvalM.returns_iff_outcome.mpr (subject_outcome_less heap n d nonzero less))

/-- Without `flag`, the body returns `n`, through the arm of `false` and the last `return`. -/
theorem subject_returns_n (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    BodyInvokes program subjectInstance [] heap [.bool false, .word n, .word d] (.word n)
      { heap with cells := heap.cells ++ subjectCells false n d } :=
  invokeBody_invokes (EvalM.returns_iff_outcome.mpr (subject_outcome_false heap n d nonzero))

/-- The function's value applies to the arguments, as a caller of `subject` asks. -/
theorem subject_applies (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero)
    (context : SourceSemantics.Context) (callerEvidence : EvidenceEnvironment) :
    CallableApplies program context callerEvidence [] heap
      (.global ⟨subjectInstantiation, []⟩) [.bool false, .word n, .word d] (.word n)
      { heap with cells := heap.cells ++ subjectCells false n d } :=
  applyFunction_applies
    (EvalM.returns_iff_outcome.mpr
      (applyFunction_of_instance subject_instance [] _ ▸ subject_outcome_false heap n d nonzero))
    context callerEvidence

/-- On a zero divisor the body of `subject` faults with `Panic(0x12)`, whatever `flag` is: the
panic of `/` inside `ratio` goes up through `ratio`'s `return`, the direct call and the
`let`. The heap is the one at the fault. -/
theorem subject_faults (heap : Heap) (flag : Bool) (n : Core.Word) :
    BodyFaults program subjectInstance [] heap [.bool flag, .word n, .word Core.Word.zero]
      (.panic 0x12)
      { heap with cells := heap.cells ++ (subjectCells flag n Core.Word.zero).take 5 } :=
  invokeBody_faults (EvalM.faults_iff_outcome.mpr (subject_outcome_zero heap flag n))

end Solcore.Prove.Eval.Test.Statements
