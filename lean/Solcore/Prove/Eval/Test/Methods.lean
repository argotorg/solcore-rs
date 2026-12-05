import Solcore.Prove.Eval
import Solcore.Prove.Eval.MethodIndex

/-!
# Test: a method call proved by unfolding the evaluator

Two traits, an implementation at `word`, an implementation with a type parameter and a
premise, and a function that calls a method, written by hand as a loader would give them:

```
trait Ratio<a> { function ratio(x: a, d: word) returns (word); }
impl Ratio<word> { function ratio(x: word, d: word) returns (word) { unchecked { return x / d; } } }
trait Scaled<a> { function scaled(x: a, d: word) returns (word); }
impl<t> Scaled<(t, bool)> where t: Ratio {
  function scaled(x: (t, bool), d: word) returns (word) {
    match (x) { case (inner, flag) { return Ratio.ratio(inner, d); } }
  }
}
function subject(n: word, d: word) returns (word) { return Scaled.scaled((n, true), d); }
```

`subject` selects `scaled` of the second implementation at `t := word`, whose body selects
`ratio` through its dictionary. The theorems conclude `BodyInvokes` and `BodyFaults` for
every heap and every word, by `simp` with the unfolding equations; each selection is one
fact by `rfl`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Methods

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## The catalog -/

def declaration (index : Nat) : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"methods", by decide⟩], by decide⟩⟩, index⟩

def ratioTraitId : Resolved.DeclarationId := declaration 1
def ratioImplId : Resolved.DeclarationId := declaration 2
def scaledTraitId : Resolved.DeclarationId := declaration 3
def scaledImplId : Resolved.DeclarationId := declaration 4
def subjectId : Resolved.DeclarationId := declaration 5

def span : Syntax.SourceSpan :=
  { source := { origin := .main, path := "methods.solc" }, startByte := 0, endByte := 0 }

/-! Syntax nodes as the catalog keeps them. The evaluator does not read them. -/

def functionSyntax (name : String) : Syntax.FunctionDecl :=
  { span
    value :=
      { signature :=
          { span, name := ⟨span, name⟩, genericParameters := none, parameters := ⟨span, []⟩
            modifiers := ⟨none, none⟩, returnsClause := none, whereClause := none }
        body := ⟨span, []⟩ } }

def traitSyntax (name : String) : Syntax.TraitDecl :=
  { span
    value :=
      { name := ⟨span, name⟩, genericParameters := ⟨span, ⟨⟨span, "a"⟩, []⟩⟩
        whereClause := none, bodySpan := span, methods := [] } }

def traitMethodSyntax (name : String) : Syntax.TraitMethod :=
  { span
    value :=
      { leadingComments := [], signature := (functionSyntax name).value.signature
        semicolon := span } }

def implSyntax (traitName : String) : Syntax.ImplDecl :=
  { span
    value :=
      { defaultMarker := none, genericParameters := none, traitName := ⟨span, traitName⟩
        headArguments := ⟨span, ⟨⟨span, .named ⟨span, ⟨⟨⟨span, "word"⟩, []⟩⟩⟩ none⟩, []⟩⟩
        whereClause := none, bodySpan := span, methods := [] } }

def implMethodSyntax (name : String) : Syntax.ImplMethod :=
  { span, value := { leadingComments := [], declaration := functionSyntax name } }

/-- `subject: Ratio`. -/
def ratioGoal (subject : TypeSystem.Ty) : ProgramPredicate :=
  { trait := .declaration ratioTraitId, subject, arguments := [] }

/-- `subject: Scaled`. -/
def scaledGoal (subject : TypeSystem.Ty) : ProgramPredicate :=
  { trait := .declaration scaledTraitId, subject, arguments := [] }

/-- The type parameter `t` of the second implementation. -/
def t : TypeSystem.TypeParameterId := ⟨scaledImplId, 0⟩

def ratioTrait : ProgramTraitSignature :=
  { id := ratioTraitId, name := "Ratio", parameters := [⟨ratioTraitId, 0⟩]
    wherePredicates := []
    methods :=
      [{ id := ⟨ratioTraitId, 0⟩, name := "ratio"
         parameters := [⟨"x", .parameter ⟨ratioTraitId, 0⟩, false⟩, ⟨"d", .word, false⟩]
         returnTypes := [.word], returnComptime := false, wherePredicates := []
         source := traitMethodSyntax "ratio" }]
    source := traitSyntax "Ratio" }

def scaledTrait : ProgramTraitSignature :=
  { id := scaledTraitId, name := "Scaled", parameters := [⟨scaledTraitId, 0⟩]
    wherePredicates := []
    methods :=
      [{ id := ⟨scaledTraitId, 0⟩, name := "scaled"
         parameters := [⟨"x", .parameter ⟨scaledTraitId, 0⟩, false⟩, ⟨"d", .word, false⟩]
         returnTypes := [.word], returnComptime := false, wherePredicates := []
         source := traitMethodSyntax "scaled" }]
    source := traitSyntax "Scaled" }

def ratioMethod : ProgramImplMethodSignature :=
  { id := ⟨ratioImplId, 0⟩, traitMethod := ⟨ratioTraitId, 0⟩, name := "ratio"
    parameters := [⟨"x", .word, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false, wherePredicates := []
    source := implMethodSyntax "ratio" }

def ratioImpl : ProgramImplementationSignature :=
  { id := ratioImplId, parameters := [], head := ratioGoal .word, wherePredicates := []
    methods := [ratioMethod], source := implSyntax "Ratio" }

def scaledMethod : ProgramImplMethodSignature :=
  { id := ⟨scaledImplId, 0⟩, traitMethod := ⟨scaledTraitId, 0⟩, name := "scaled"
    parameters := [⟨"x", .product (.parameter t) .bool, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false, wherePredicates := []
    source := implMethodSyntax "scaled" }

def scaledImpl : ProgramImplementationSignature :=
  { id := scaledImplId, parameters := [t], head := scaledGoal (.product (.parameter t) .bool)
    wherePredicates := [ratioGoal (.parameter t)]
    methods := [scaledMethod], source := implSyntax "Scaled" }

/-- The first child fixes a where-only parameter. The second must still prove its own goal. -/
private def whereOnly : ProgramImplementationSignature :=
  { scaledImpl with head := scaledGoal .bool, wherePredicates := [ratioGoal (.parameter t), ratioGoal .bool] }

example : implementationSubstitution? whereOnly (scaledGoal .bool) [ratioGoal .word, ratioGoal .bool] =
    some [(t, .word)] := rfl

example : implementationSubstitution? whereOnly (scaledGoal .bool) [ratioGoal .bool, ratioGoal .word] =
    none := rfl

def subjectType : TypeSystem.Ty := .function (.product .word .word) .word

def subjectSignature : ProgramFunctionSignature :=
  { id := subjectId, name := "subject"
    parameters := [⟨"n", .word, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false
    scheme := { parameters := [], predicates := [], body := subjectType }
    source := functionSyntax "subject" }

def signatures : ProgramSignatures :=
  { functions := [subjectSignature], implRules := [ratioImpl.implRule, scaledImpl.implRule]
    traits := [ratioTrait, scaledTrait], implementations := [ratioImpl, scaledImpl] }

/-! ## The bodies -/

def binder (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : TypedBinder :=
  { id := ⟨owner, index⟩, name, scheme := .mono type }

theorem binder_id (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : (binder owner index name type).id = ⟨owner, index⟩ := rfl

theorem binder_type (owner : Resolved.DeclarationId) (index : Nat) (name : String)
    (type : TypeSystem.Ty) : (binder owner index name type).scheme.body = type := rfl

/-! ### `ratio` at `word` -/

def ratioExpression (index : Nat) : ExpressionId := ⟨⟨ratioImplId, index⟩⟩
def ratioStatement (index : Nat) : StatementId := ⟨⟨ratioImplId, index⟩⟩

def ratioX : ExpressionNode :=
  { id := ratioExpression 0, span, type := .word
    form := .reference "x" (.local ⟨ratioImplId, 0⟩) }

def ratioD : ExpressionNode :=
  { id := ratioExpression 1, span, type := .word
    form := .reference "d" (.local ⟨ratioImplId, 1⟩) }

def ratioQuotient : ExpressionNode :=
  { id := ratioExpression 2, span, type := .word
    form := .binary (ratioExpression 0) .uncheckedDivide (ratioExpression 1) }

def ratioReturn : StatementNode :=
  { id := ratioStatement 3, span, type := .word
    form := .returnStmt (some (ratioExpression 2)) }

def ratioSource : TypedSource :=
  { owner := ratioImplId
    inputs := [binder ratioImplId 0 "x" .word, binder ratioImplId 1 "d" .word]
    roots := [.statement (ratioStatement 3)]
    nodes := [.expression ratioX, .expression ratioD, .expression ratioQuotient,
      .statement ratioReturn] }

def ratioDefinition : MethodDefinition :=
  { id := ⟨ratioImplId, 0⟩
    body :=
      { owner := ratioImplId, type := subjectType, resultType := .word
        solvedRequirements := [], source := ratioSource } }

/-! ### `scaled`, as a function of what stands for `t` -/

def scaledExpression (index : Nat) : ExpressionId := ⟨⟨scaledImplId, index⟩⟩
def scaledStatement (index : Nat) : StatementId := ⟨⟨scaledImplId, index⟩⟩

def scaledX (type : TypeSystem.Ty) : ExpressionNode :=
  { id := scaledExpression 0, span, type := .product type .bool
    form := .reference "x" (.local ⟨scaledImplId, 0⟩) }

def scaledInner (type : TypeSystem.Ty) : ExpressionNode :=
  { id := scaledExpression 1, span, type
    form := .reference "inner" (.local ⟨scaledImplId, 3⟩) }

def scaledD : ExpressionNode :=
  { id := scaledExpression 2, span, type := .word
    form := .reference "d" (.local ⟨scaledImplId, 1⟩) }

def scaledCall : ExpressionNode :=
  { id := scaledExpression 3, span, type := .word
    form := .methodCall ratioTraitId "ratio" [] [scaledExpression 1, scaledExpression 2]
    requirements := [⟨0⟩] }

def scaledReturn : StatementNode :=
  { id := scaledStatement 4, span, type := .word
    form := .returnStmt (some (scaledExpression 3)) }

def scaledCases (type : TypeSystem.Ty) : List TypedMatchCase :=
  [{ span, body := [scaledStatement 4]
     pattern :=
      { source := .tuple span 2, type := .product type .bool
        resolution :=
          .tuple [.binder (binder scaledImplId 3 "inner" type),
            .binder (binder scaledImplId 4 "flag" .bool)] } }]

def scaledResolution (type : TypeSystem.Ty) : MatchResolution :=
  { scrutinee := scaledExpression 0, hiddenScrutinee := ⟨scaledImplId, 2⟩
    cases := scaledCases type, defaultBody := none }

def scaledMatch (type : TypeSystem.Ty) : StatementNode :=
  { id := scaledStatement 5, span, type := .word, form := .matchWith (scaledResolution type) }

def scaledSource (type : TypeSystem.Ty) : TypedSource :=
  { owner := scaledImplId
    inputs := [binder scaledImplId 0 "x" (.product type .bool), binder scaledImplId 1 "d" .word]
    roots := [.statement (scaledStatement 5)]
    nodes := [.expression (scaledX type), .expression (scaledInner type), .expression scaledD,
      .expression scaledCall, .statement scaledReturn, .statement (scaledMatch type)] }

/-- The requirement of `scaled`'s body: `t: Ratio`, by the implementation's premise. -/
def scaledRequirement : SolvedRequirement :=
  { id := ⟨0⟩, predicate := ratioGoal (.parameter t)
    evidence := .assumption (ratioGoal (.parameter t)) }

def scaledDefinition : MethodDefinition :=
  { id := ⟨scaledImplId, 0⟩
    body :=
      { owner := scaledImplId
        type := .function (.product (.product (.parameter t) .bool) .word) .word
        resultType := .word, solvedRequirements := [scaledRequirement]
        source := scaledSource (.parameter t) } }

/-! ### `subject` -/

def subjectExpression (index : Nat) : ExpressionId := ⟨⟨subjectId, index⟩⟩
def subjectStatement (index : Nat) : StatementId := ⟨⟨subjectId, index⟩⟩

def subjectN : ExpressionNode :=
  { id := subjectExpression 0, span, type := .word
    form := .reference "n" (.local ⟨subjectId, 0⟩) }

def subjectTrue : ExpressionNode :=
  { id := subjectExpression 1, span, type := .bool
    form := .reference "true" (.builtinBoolean true) }

def subjectPair : ExpressionNode :=
  { id := subjectExpression 2, span, type := .product .word .bool
    form := .tuple [subjectExpression 0, subjectExpression 1] }

def subjectD : ExpressionNode :=
  { id := subjectExpression 3, span, type := .word
    form := .reference "d" (.local ⟨subjectId, 1⟩) }

def subjectCall : ExpressionNode :=
  { id := subjectExpression 4, span, type := .word
    form := .methodCall scaledTraitId "scaled" [] [subjectExpression 2, subjectExpression 3]
    requirements := [⟨0⟩] }

def subjectReturn : StatementNode :=
  { id := subjectStatement 5, span, type := .word
    form := .returnStmt (some (subjectExpression 4)) }

def subjectSource : TypedSource :=
  { owner := subjectId
    inputs := [binder subjectId 0 "n" .word, binder subjectId 1 "d" .word]
    roots := [.statement (subjectStatement 5)]
    nodes := [.expression subjectN, .expression subjectTrue, .expression subjectPair,
      .expression subjectD, .expression subjectCall, .statement subjectReturn] }

/-- The requirement of `subject`'s body: `(word, bool): Scaled`, by the second
implementation on `word: Ratio` by the first. -/
def subjectRequirement : SolvedRequirement :=
  { id := ⟨0⟩, predicate := scaledGoal (.product .word .bool)
    evidence := .implementation
      (.byImpl (scaledGoal (.product .word .bool)) (.declaration scaledImplId)
        [.byImpl (ratioGoal .word) (.declaration ratioImplId) []]) }

def subjectBody : BodyDefinition :=
  { owner := subjectId, type := subjectType, resultType := .word
    solvedRequirements := [subjectRequirement], source := subjectSource }

def subjectInstantiation : DeclarationInstantiation :=
  { declaration := subjectId, parameterSubstitution := [], type := subjectType
    predicates := [], parameterComptime := [false, false], returnComptime := false }

def program : SourceSemantics.Program :=
  { signatures, functions := [⟨subjectBody⟩], methods := [ratioDefinition, scaledDefinition] }

/-! ## The instances, their dictionaries and contexts -/

def ratioEntry : MethodEntry := ⟨ratioImpl, ratioTrait, ratioMethod, ratioDefinition⟩
def scaledEntry : MethodEntry := ⟨scaledImpl, scaledTrait, scaledMethod, scaledDefinition⟩

/-- `ratio` of the first implementation. -/
def ratioInstance : BodyInstance := methodBodyInstance program ratioEntry []

/-- `scaled` of the second implementation at `t := word`. -/
def scaledInstance : BodyInstance := methodBodyInstance program scaledEntry [(t, .word)]

def subjectInstance : BodyInstance :=
  functionBodyInstance program ⟨subjectBody⟩ subjectInstantiation

/-- The closed evidence of `word: Ratio`. -/
def ratioEvidence : TraitEvidence :=
  .implementation (ratioGoal .word) (.declaration ratioImplId) []

/-- The dictionary of `scaled` at `t := word`: its premise `word: Ratio`. -/
def scaledDictionary : EvidenceEnvironment := [(ratioGoal .word, ratioEvidence)]

def ratioContext : SourceSemantics.Context :=
  (ratioInstance.context.withLocal ⟨ratioImplId, 0⟩ (.mono .word)).withLocal ⟨ratioImplId, 1⟩
    (.mono .word)

def scaledContext : SourceSemantics.Context :=
  (scaledInstance.context.withLocal ⟨scaledImplId, 0⟩ (.mono (.product .word .bool))).withLocal
    ⟨scaledImplId, 1⟩ (.mono .word)

/-- The context of the arm of `scaled`'s `match`, with `inner` and `flag`. -/
def scaledArmContext : SourceSemantics.Context :=
  (scaledContext.withLocal ⟨scaledImplId, 3⟩ (.mono .word)).withLocal ⟨scaledImplId, 4⟩
    (.mono .bool)

def subjectContext : SourceSemantics.Context :=
  (subjectInstance.context.withLocal ⟨subjectId, 0⟩ (.mono .word)).withLocal ⟨subjectId, 1⟩
    (.mono .word)

/-! ## The facts of the program, by `rfl` -/

theorem ratio_source : ratioInstance.source = ratioSource := rfl
theorem ratio_result : ratioInstance.resultType = .word := rfl
theorem ratio_covers : evidenceCovers ratioInstance.context [] = true := rfl
theorem ratio_roots : statementRoots? ratioSource.roots = some [ratioStatement 3] := rfl
theorem ratio_parameters :
    ratioSource.inputs = [binder ratioImplId 0 "x" .word, binder ratioImplId 1 "d" .word] := rfl
theorem ratio_inputs :
    extendBinders? ratioSource.owner ratioInstance.context ratioSource.inputs =
      some ratioContext := rfl

theorem lookup_ratioX : ratioSource.lookupExpression? (ratioExpression 0) = some ratioX := rfl
theorem lookup_ratioD : ratioSource.lookupExpression? (ratioExpression 1) = some ratioD := rfl
theorem lookup_ratioQuotient :
    ratioSource.lookupExpression? (ratioExpression 2) = some ratioQuotient := rfl
theorem lookup_ratioReturn :
    ratioSource.lookupStatement? (ratioStatement 3) = some ratioReturn := rfl

/-- The source of `scaled` at `t := word` is the definition's under the substitution. -/
theorem scaled_source : scaledInstance.source = scaledSource .word := rfl
theorem scaled_result : scaledInstance.resultType = .word := rfl
theorem scaled_covers : evidenceCovers scaledInstance.context scaledDictionary = true := rfl
theorem scaled_roots :
    statementRoots? (scaledSource .word).roots = some [scaledStatement 5] := rfl
theorem scaled_parameters :
    (scaledSource .word).inputs =
      [binder scaledImplId 0 "x" (.product .word .bool), binder scaledImplId 1 "d" .word] := rfl
theorem scaled_inputs :
    extendBinders? (scaledSource .word).owner scaledInstance.context (scaledSource .word).inputs =
      some scaledContext := rfl

theorem lookup_scaledX :
    (scaledSource .word).lookupExpression? (scaledExpression 0) = some (scaledX .word) := rfl
theorem lookup_scaledInner :
    (scaledSource .word).lookupExpression? (scaledExpression 1) = some (scaledInner .word) := rfl
theorem lookup_scaledD :
    (scaledSource .word).lookupExpression? (scaledExpression 2) = some scaledD := rfl
theorem lookup_scaledCall :
    (scaledSource .word).lookupExpression? (scaledExpression 3) = some scaledCall := rfl
theorem lookup_scaledReturn :
    (scaledSource .word).lookupStatement? (scaledStatement 4) = some scaledReturn := rfl
theorem lookup_scaledMatch :
    (scaledSource .word).lookupStatement? (scaledStatement 5) = some (scaledMatch .word) := rfl

/-- The same lookup without evaluating the substitution: from the node of the definition's
source, which is what a loader's fact is about. -/
theorem lookup_scaledCall_instance :
    scaledInstance.source.lookupExpression? (scaledExpression 3) =
      some (StructuralSubstitution.applyExpressionNode [(t, .word)] scaledCall) :=
  lookupExpression?_applyTypedSource (source := scaledSource (.parameter t)) rfl [(t, .word)]

theorem scaled_scrutinee : (scaledResolution .word).scrutinee = scaledExpression 0 := rfl
theorem scaled_cases : (scaledResolution .word).cases = scaledCases .word := rfl
theorem scaled_default : (scaledResolution .word).defaultBody = none := rfl

/-- The arm of `scaled`'s `match` on a pair, whatever its components are. -/
theorem scaled_select (inner flag : Value) :
    selectCase? scaledContext (.product inner flag) (scaledCases .word) none =
      some (.arm [scaledStatement 4]
        [(binder scaledImplId 3 "inner" .word, inner),
          (binder scaledImplId 4 "flag" .bool, flag)]) := rfl

theorem scaled_arm :
    extendBinders? (scaledSource .word).owner scaledContext
        [binder scaledImplId 3 "inner" .word, binder scaledImplId 4 "flag" .bool] =
      some scaledArmContext := rfl

/-- In the arm, `Ratio.ratio` is the first implementation's, under the empty dictionary. -/
theorem scaled_selects :
    selectMethod? program scaledArmContext scaledDictionary "ratio" [] [⟨0⟩] =
      some (ratioInstance, []) := rfl

theorem subject_instance :
    functionInstance? program subjectInstantiation = some subjectInstance := rfl
theorem subject_source : subjectInstance.source = subjectSource := rfl
theorem subject_result : subjectInstance.resultType = .word := rfl
theorem subject_covers : evidenceCovers subjectInstance.context [] = true := rfl
theorem subject_roots : statementRoots? subjectSource.roots = some [subjectStatement 5] := rfl
theorem subject_parameters :
    subjectSource.inputs = [binder subjectId 0 "n" .word, binder subjectId 1 "d" .word] := rfl
theorem subject_inputs :
    extendBinders? subjectSource.owner subjectInstance.context subjectSource.inputs =
      some subjectContext := rfl

theorem lookup_subjectN :
    subjectSource.lookupExpression? (subjectExpression 0) = some subjectN := rfl
theorem lookup_subjectTrue :
    subjectSource.lookupExpression? (subjectExpression 1) = some subjectTrue := rfl
theorem lookup_subjectPair :
    subjectSource.lookupExpression? (subjectExpression 2) = some subjectPair := rfl
theorem lookup_subjectD :
    subjectSource.lookupExpression? (subjectExpression 3) = some subjectD := rfl
theorem lookup_subjectCall :
    subjectSource.lookupExpression? (subjectExpression 4) = some subjectCall := rfl
theorem lookup_subjectReturn :
    subjectSource.lookupStatement? (subjectStatement 5) = some subjectReturn := rfl

/-- The indexed second entry is also the first hit in every extension of this catalog. -/
theorem scaled_entry_at {p : SourceSemantics.Program} (ext : program.Extends p) :
    methodEntry? p (scaledGoal (.product .word .bool)) scaledImplId "scaled" =
      some scaledEntry :=
  methodEntry?_of_indices (entry := scaledEntry) ext (by constructor <;> decide)
    (implIndex := 1) (traitIndex := 1) (methodIndex := 0) (bodyIndex := 1)
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl

/-- In `subject`, `Scaled.scaled` is the second implementation's at `t := word`, under the
dictionary that holds its premise. -/
theorem subject_selects :
    selectMethod? program subjectContext [] "scaled" [] [⟨0⟩] =
      some (scaledInstance, scaledDictionary) := by
  rw [selectMethod?_of_entry (requirement := subjectRequirement) (premises := [ratioEvidence])
    rfl rfl (scaled_entry_at (.refl _))]
  exact selectEntry?_of_facts (head := [(t, .word)]) (methodEvidence := [])
    rfl rfl rfl rfl scaled_covers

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

/-! ## The equations of the evaluator, and the facts of each body -/

/-- `simp` with the equations that do not depend on the program, and with the facts given. -/
local macro "unfold_evaluator" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [evalForm_reference, evalForm_binary, evalForm_tuple, evalReference, evalLocal,
    evalCoercions, evalExpressions_nil, evalExpressions_cons, evalStatementForm_returnValue,
    evalStatements_nil, evalStatements_cons, lookupLocal?, shortCircuit?, evaluatesRight,
    applyBinary, packValues, operandType?, ownedRequirements?, coercionRequirementIds,
    allocateBinders, allocate, allocateCell, leave, restoreControl, binder_id, binder_type,
    readCell?_fresh, readCell?_fresh_zero, require_some, test_true, EvalM.outcome_bind,
    EvalM.outcome_pure, EvalM.outcome_get, EvalM.outcome_set, EvalM.outcome_fault, $facts,*])

/-- The facts of `ratio`'s body. -/
local macro "unfold_ratio" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| unfold_evaluator [invokeBody_of_facts ratio_covers (ratio_source ▸ ratio_roots)
      (ratio_source ▸ ratio_inputs), ratio_source, ratio_parameters,
    evalFunctionStatements_last lookup_ratioReturn, evalStatement_of_lookup lookup_ratioReturn,
    evalExpression_of_lookup lookup_ratioX, evalExpression_of_lookup lookup_ratioD,
    evalExpression_of_lookup lookup_ratioQuotient, lookup_ratioX, ratioX, ratioD, ratioQuotient,
    ratioReturn, $facts,*])

/-! ## `ratio` at `word` -/

theorem ratio_outcome (heap : Heap) (x d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    (invokeBody program ratioInstance [] [.word x, .word d]).outcome heap =
      some (.ok (.word (x.udiv d)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word x) },
             { type := .word, value := some (.word d) }] }) := by
  unfold_ratio [unchecked_divide _ _ nonzero]

theorem ratio_outcome_zero (heap : Heap) (x : Core.Word) :
    (invokeBody program ratioInstance [] [.word x, .word Core.Word.zero]).outcome heap =
      some (.error (.fault (.panic 0x12)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word x) },
             { type := .word, value := some (.word Core.Word.zero) }] }) := by
  unfold_ratio [unchecked_divide_zero, unchecked_divide_panics]

/-! ## `scaled` at `t := word` -/

/-- The cells that a run of `scaled` leaves: its two parameters, the hidden scrutinee of its
`match`, `inner` and `flag`, and the two of `ratio`. -/
def scaledCells (n : Core.Word) (flag : Bool) (d : Core.Word) : List Cell :=
  [{ type := .product .word .bool, value := some (.product (.word n) (.bool flag)) },
    { type := .word, value := some (.word d) },
    { type := .product .word .bool, value := some (.product (.word n) (.bool flag)) },
    { type := .word, value := some (.word n) }, { type := .bool, value := some (.bool flag) },
    { type := .word, value := some (.word n) }, { type := .word, value := some (.word d) }]

/-- The facts of `scaled`'s body at `t := word`. -/
local macro "unfold_scaled" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| unfold_evaluator [invokeBody_of_facts scaled_covers (scaled_source ▸ scaled_roots)
      (scaled_source ▸ scaled_inputs), scaled_source, scaled_parameters,
    evalFunctionStatements_last lookup_scaledMatch, evalStatement_of_lookup lookup_scaledMatch,
    evalStatement_of_lookup lookup_scaledReturn, evalExpression_of_lookup lookup_scaledX,
    evalExpression_of_lookup lookup_scaledInner, evalExpression_of_lookup lookup_scaledD,
    evalExpression_of_lookup lookup_scaledCall,
    evalStatementForm_match (resolution := scaledResolution .word) lookup_scaledX,
    evalForm_methodCall scaled_selects, scaled_scrutinee, scaled_cases, scaled_default,
    scaled_select, scaled_arm, lookup_scaledX, scaledX, scaledInner, scaledD, scaledCall,
    scaledReturn, scaledMatch, scaledCells, $facts,*])

theorem scaled_outcome (heap : Heap) (n d : Core.Word) (flag : Bool)
    (nonzero : d ≠ Core.Word.zero) :
    (invokeBody program scaledInstance scaledDictionary
        [.product (.word n) (.bool flag), .word d]).outcome heap =
      some (.ok (.word (n.udiv d)), { heap with cells := heap.cells ++ scaledCells n flag d }) := by
  unfold_scaled [ratio_outcome _ _ _ nonzero]

theorem scaled_outcome_zero (heap : Heap) (n : Core.Word) (flag : Bool) :
    (invokeBody program scaledInstance scaledDictionary
        [.product (.word n) (.bool flag), .word Core.Word.zero]).outcome heap =
      some (.error (.fault (.panic 0x12)),
        { heap with cells := heap.cells ++ scaledCells n flag Core.Word.zero }) := by
  unfold_scaled [ratio_outcome_zero]

/-! ## `subject` -/

/-- The facts of `subject`'s body. -/
local macro "unfold_subject" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| unfold_evaluator [invokeBody_of_facts subject_covers
      (subject_source ▸ subject_roots) (subject_source ▸ subject_inputs), subject_source,
    subject_parameters, evalFunctionStatements_last lookup_subjectReturn,
    evalStatement_of_lookup lookup_subjectReturn, evalExpression_of_lookup lookup_subjectN,
    evalExpression_of_lookup lookup_subjectTrue, evalExpression_of_lookup lookup_subjectPair,
    evalExpression_of_lookup lookup_subjectD, evalExpression_of_lookup lookup_subjectCall,
    evalForm_methodCall subject_selects, lookup_subjectN, subjectN, subjectTrue, subjectPair,
    subjectD, subjectCall, subjectReturn, scaledCells, $facts,*])

theorem subject_outcome (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    (invokeBody program subjectInstance [] [.word n, .word d]).outcome heap =
      some (.ok (.word (n.udiv d)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word n) },
             { type := .word, value := some (.word d) }] ++ scaledCells n true d }) := by
  unfold_subject [scaled_outcome _ _ _ _ nonzero]

theorem subject_outcome_zero (heap : Heap) (n : Core.Word) :
    (invokeBody program subjectInstance [] [.word n, .word Core.Word.zero]).outcome heap =
      some (.error (.fault (.panic 0x12)),
        { heap with cells := heap.cells ++
            [{ type := .word, value := some (.word n) },
             { type := .word, value := some (.word Core.Word.zero) }] ++
            scaledCells n true Core.Word.zero }) := by
  unfold_subject [scaled_outcome_zero]

/-! ## The judgments -/

/-- `subject` returns the quotient: through the method of the implementation at
`(t, bool)` with `t := word`, and from there through the method that its premise gives. -/
theorem subject_returns (heap : Heap) (n d : Core.Word) (nonzero : d ≠ Core.Word.zero) :
    BodyInvokes program subjectInstance [] heap [.word n, .word d] (.word (n.udiv d))
      { heap with cells := heap.cells ++
          [{ type := .word, value := some (.word n) },
           { type := .word, value := some (.word d) }] ++ scaledCells n true d } :=
  invokeBody_invokes (EvalM.returns_iff_outcome.mpr (subject_outcome heap n d nonzero))

/-- On a zero divisor `subject` faults with `Panic(0x12)`: the panic of `/` in the first
implementation's `ratio` goes up through two method calls and the arm of a `match`. -/
theorem subject_faults (heap : Heap) (n : Core.Word) :
    BodyFaults program subjectInstance [] heap [.word n, .word Core.Word.zero] (.panic 0x12)
      { heap with cells := heap.cells ++
          [{ type := .word, value := some (.word n) },
           { type := .word, value := some (.word Core.Word.zero) }] ++
          scaledCells n true Core.Word.zero } :=
  invokeBody_faults (EvalM.faults_iff_outcome.mpr (subject_outcome_zero heap n))

end Solcore.Prove.Eval.Test.Methods
