import Solcore.SourceSemantics.Dynamic.MethodSelectionLaws

/-! A primary child fixes the instantiation of a parameter absent from the impl head. -/
namespace Tests.WhereOnlySelection
open Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic

private def emptySpan : Syntax.SourceSpan := ⟨⟨.standard, ""⟩, 0, 0⟩

private def emptyIdentifier : Syntax.Identifier := ⟨emptySpan, ""⟩

private def emptyFunctionSignature : Syntax.FunctionSignature := {
  span := emptySpan
  name := emptyIdentifier
  genericParameters := none
  parameters := ⟨emptySpan, []⟩
  modifiers := ⟨none, none⟩
  returnsClause := none
  whereClause := none
}

private def emptyFunctionDecl : Syntax.FunctionDecl :=
  ⟨emptySpan, { signature := emptyFunctionSignature, body := ⟨emptySpan, []⟩ }⟩

private def emptyTraitMethod : Syntax.TraitMethod :=
  ⟨emptySpan, {
    leadingComments := []
    signature := emptyFunctionSignature
    semicolon := emptySpan }⟩

private def emptyTraitDecl : Syntax.TraitDecl :=
  ⟨emptySpan, {
    name := emptyIdentifier
    genericParameters := ⟨emptySpan, ⟨emptyIdentifier, []⟩⟩
    whereClause := none
    bodySpan := emptySpan
    methods := [] }⟩

private def emptyImplMethod : Syntax.ImplMethod :=
  ⟨emptySpan, { leadingComments := [], declaration := emptyFunctionDecl }⟩

private def emptyTypeExpr : Syntax.TypeExpr :=
  ⟨emptySpan, .named ⟨emptySpan, ⟨⟨emptyIdentifier, []⟩⟩⟩ none⟩

private def emptyImplDecl : Syntax.ImplDecl :=
  ⟨emptySpan, {
    defaultMarker := none
    genericParameters := none
    traitName := emptyIdentifier
    headArguments := ⟨emptySpan, ⟨emptyTypeExpr, []⟩⟩
    whereClause := none
    bodySpan := emptySpan
    methods := [] }⟩

private def tid : Resolved.DeclarationId := ⟨⟨.main, ⟨[⟨"det", by decide⟩], by decide⟩⟩, 0⟩
private def iid : Resolved.DeclarationId := { tid with declarationIndex := 1 }
private def x : TypeSystem.TypeParameterId := ⟨iid, 0⟩
private def goal : ProgramPredicate := ⟨.declaration tid, .word, []⟩
private abbrev intP := ProgramSignatures.builtinIntPredicate
private def traitMethod : ProgramTraitMethodSignature := {
  id := ⟨tid, 0⟩, name := "get", parameters := [], returnTypes := [], returnComptime := false
  wherePredicates := [], source := emptyTraitMethod }
private def tr : ProgramTraitSignature := {
  id := tid, name := "Probe", parameters := [⟨tid, 0⟩], wherePredicates := [], source := emptyTraitDecl
  methods := [traitMethod] }
private def met : ProgramImplMethodSignature := {
  id := ⟨iid, 0⟩, traitMethod := ⟨tid, 0⟩, name := "get", parameters := [], returnTypes := []
  returnComptime := false, wherePredicates := [], source := emptyImplMethod }
private def impl : ProgramImplementationSignature := {
  id := iid, parameters := [x], head := goal, wherePredicates := [intP (.parameter x)]
  methods := [met], source := emptyImplDecl }
private def proxyNode : ExpressionNode := {
  id := ⟨⟨iid, 0⟩⟩, span := emptySpan, form := .proxy (.parameter x), type := .proxy (.parameter x) }
private def stmt (n : Nat) (f : StatementForm) : StatementNode := ⟨⟨⟨iid, n⟩⟩, emptySpan, .unit, f⟩
private def src : TypedSource := {
  owner := iid, inputs := [], roots := [.statement ⟨⟨iid, 1⟩⟩, .statement ⟨⟨iid, 2⟩⟩]
  nodes := [.expression proxyNode, .statement (stmt 1 (.expression proxyNode.id true)),
    .statement (stmt 2 (.returnStmt none))] }
private def defn : MethodDefinition :=
  MethodDefinition.mk met.id {owner := iid, type := .function .unit .unit, resultType := .unit, solvedRequirements := [], source := src}
private def prog : Program :=
  ⟨{functions := [], implRules := [impl.implRule], traits := [tr], implementations := [impl]}, [], [defn]⟩
private def intW : TraitEvidence := .implementation (intP .word) (.builtin .intWord) []
private def intI : TraitEvidence := .implementation (intP .integer) (.builtin .intInteger) []
private def primary : TraitEvidence := .implementation goal (.declaration iid) [intW]
private def row : SolvedRequirement := ⟨⟨0⟩, goal, .assumption goal⟩
private def ctx := declarationContext prog.signatures iid [] [goal] [row]
private def caller : EvidenceEnvironment := [(goal, primary), (intP .word, intW), (intP .integer, intI)]
private def σ (ty : TypeSystem.Ty) : TypeSystem.ParameterSubstitution := [(x, ty)]
private def bodyAt (ty : TypeSystem.Ty) : BodyInstance := {
  context := declarationContext prog.signatures iid [] [intP ty] []
  resultType := .unit, source := StructuralSubstitution.applyTypedSource (σ ty) defn.body.source }

private theorem exactKeys (ty : TypeSystem.Ty) : SourceSemantics.ParameterSubstitution.Exact (σ ty) [x] :=
  ⟨by simp, .refl _⟩

private theorem validW : EvidenceValid [] prog.signatures.resolutionRules (intP .word) intW :=
  .implementation (rule := ProgramSignatures.builtinIntWordRule) (List.mem_append_left _ (.head _)) rfl
    (.intro ⟨[], []⟩ ⟨⟨.nil, .nil⟩, ExactSubstitution.empty⟩ rfl rfl) .nil
private theorem validI : EvidenceValid [] prog.signatures.resolutionRules (intP .integer) intI :=
  .implementation (rule := ProgramSignatures.builtinIntIntegerRule) (List.mem_append_left _ (.tail _ (.head _))) rfl
    (.intro ⟨[], []⟩ ⟨⟨.nil, .nil⟩, ExactSubstitution.empty⟩ rfl rfl) .nil

private theorem validPrimary : EvidenceValid [] prog.signatures.resolutionRules goal primary := by
  apply EvidenceValid.implementation (rule := impl.implRule)
    (List.mem_append_right _ (.head _)) rfl
    (premiseGoals := [intP .word])
  · exact .intro ⟨σ .word, []⟩ ⟨exactKeys _, ExactSubstitution.empty⟩ rfl rfl
  · exact .cons validW .nil

theorem caller_covers : caller.Covers ctx := by
  constructor
  · intro g e look
    cases look with
    | head => exact validPrimary
    | tail _ look =>
      cases look with
      | head => exact validW
      | tail _ look =>
        cases look with
        | head => exact validI
        | tail _ impossible => cases impossible
  · intro g mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head⟩

example : MethodSelection.selectionOK prog := by rfl

private theorem selects : RequirementSelectsMethod prog ctx caller ⟨0⟩ goal "get" defn primary :=
  .intro (.intro (requirement := row) ⟨.head _, rfl⟩ rfl (.assumption _)
    (.intro (.intro (.assumption _) (.assumption (.head _)))) (.assumption .head) validPrimary)
    (.source (implementation := impl) (method := met) (.head _) rfl (.head _) rfl (.head _) rfl)


theorem chosen :
    MethodSelected prog ctx caller "Probe" "get" [] [⟨0⟩] (bodyAt .word) [(intP .word, intW)] := by
  refine .intro (methodEvidence := []) selects (implementation := impl)
    (trait := tr) (method := met) (substitution := σ .word) ⟨[intW], rfl⟩
    (.head _) (.head _) rfl rfl ⟨rfl, exactKeys _, rfl⟩ (.head _) rfl rfl .nil
    (.intro (.head _) (.head _) (.head _) rfl (.head _) rfl rfl (exactKeys _)
      (by
        intro a t mem
        cases List.mem_singleton.mp mem
        exact ⟨⟨.nil, fun _ h => nomatch h⟩, .builtin .word⟩) rfl rfl rfl) ⟨rfl, rfl⟩ ?_
  constructor
  · intro g e look
    cases look with
    | head => exact validW
    | tail _ impossible => cases impossible
  · intro g mem; obtain rfl := List.mem_singleton.mp mem; exact ⟨_, .head⟩

theorem onlyWord (selection : MethodSelected prog ctx caller name "get" [] [⟨0⟩] body dict) :
    body = bodyAt .word ∧ dict = [(intP .word, intW)] :=
  MethodSelection.method_functional (by rfl) (show RequirementIdsUnique ctx from by change ([_] : List RequirementId).Nodup; simp) selection chosen

example : ¬ MethodSelected prog ctx caller "Probe" "get" [] [⟨0⟩]
    (bodyAt .integer) [(intP .integer, intI)] := by
  intro run
  exact (by decide : (bodyAt .integer).source ≠ (bodyAt .word).source) (congrArg BodyInstance.source (onlyWord run).1)

end Tests.WhereOnlySelection
