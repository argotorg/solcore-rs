import Solcore.SourceSemantics.Dynamic.Fault

/-! Raw mapping reads and direct-call requirement diagnostics. -/
set_option autoImplicit false
namespace Solcore.Test.RawFormExclusion
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

private def node (owner : Resolved.DeclarationId) (span : Syntax.SourceSpan) (index : Nat)
    (ty : TypeSystem.Ty) (form : ExpressionForm) : ExpressionNode :=
  { id := ⟨⟨owner, index⟩⟩, span, type := ty, form }

private theorem same_node {s i n m} (unique : NodeOccurrencesUnique s)
    (a : ContainsExpression s i n) (b : ContainsExpression s i m) : n = m :=
  Option.some.inj ((lookupExpression?_complete unique a).symm.trans (lookupExpression?_complete unique b))

/-- Arbitrary entries include both the empty mapping and a stored boolean key.
Neither lookup nor default can bypass the declared word key. -/
example (p : Program) (c : SourceSemantics.Context) (d : EvidenceEnvironment)
    (owner : Resolved.DeclarationId) (span : Syntax.SourceSpan) (entries : List (Value × Value)) :
    ∃ s env h id, NodeOccurrencesUnique s ∧
      ExpressionFaults p c d s env h id (.typeMismatch .word .bool) h ∧
      ∀ v k, ¬ ExpressionEvaluates p c d s env h id v k := by
  let binder : Resolved.LocalId := ⟨owner, 0⟩
  let table := Value.mapping .word .word entries
  let cell : Cell := { type := .mapping .word .word, value := some table }
  let h : Heap := {cells := [cell], evm := default}
  let env : Environment := [(binder, ⟨0⟩)]
  let base := node owner span 0 cell.type (.reference "table" (.local binder))
  let key := node owner span 1 .bool (.reference "true" (.builtinBoolean true))
  let index := node owner span 2 .word (.index base.id key.id)
  let s : TypedSource := ⟨owner, [], [], [.expression base, .expression key, .expression index]⟩
  have unique : NodeOccurrencesUnique s := by
    simp [s, NodeOccurrencesUnique, nodeOccurrenceIds, Node.occurrenceId, Node.id, NodeId.occurrenceId, base, key, index, node]
  have B : ContainsExpression s base.id base := ⟨.head _, rfl⟩
  have K : ContainsExpression s key.id key := ⟨.tail _ (.head _), rfl⟩
  have I : ContainsExpression s index.id index := ⟨.tail _ (.tail _ (.head _)), rfl⟩
  have location : Environment.LooksUp env binder ⟨0⟩ := .head
  have read : Heap.Reads h ⟨0⟩ cell := .intro .head
  have baseRun : ExpressionEvaluates p c d s env h base.id table h :=
    .intro B (.«local» rfl location read rfl rfl) .nil
  have keyRun : ExpressionEvaluates p c d s env h key.id (.bool true) h :=
    .intro K (.builtinBoolean rfl) .nil
  have mismatch : runtimeType .bool ≠ runtimeType .word := by decide
  refine ⟨s, env, h, index.id, unique, .form I (.indexKeyType (coercions := []) (requirements := []) rfl baseRun keyRun (.bool true) mismatch), ?_⟩
  have baseAgrees {v k} (run : ExpressionEvaluates p c d s env h base.id v k) : table = v ∧ h = k := by
    cases run with
    | intro mem form path =>
      cases same_node unique B mem
      change CoercionPathExecutes _ _ _ _ [] _ _ _ at path
      cases path
      change ExpressionFormEvaluates _ _ _ _ _ _ (.reference "table" (.local binder)) _ _ _ _ at form
      cases form with
      | «local» _ loc rd _ init =>
        cases location.functional loc
        cases read.functional rd
        exact ⟨Option.some.inj init, rfl⟩
      | localEmptyMapping _ loc rd _ _ empty _ =>
        cases location.functional loc
        cases read.functional rd
        cases empty
    | generalizedLocal mem form _ loc rd desc _ _ _ =>
      cases same_node unique B mem
      cases form
      cases location.functional loc
      cases read.functional rd
      cases desc
  have keyAgrees {v k} (run : ExpressionEvaluates p c d s env h key.id v k) : .bool true = v := by
    cases run with
    | intro mem form path =>
      cases same_node unique K mem
      change CoercionPathExecutes _ _ _ _ [] _ _ _ at path
      cases path
      change ExpressionFormEvaluates _ _ _ _ _ _ (.reference "true" (.builtinBoolean true)) _ _ _ _ at form
      cases form
      rfl
    | generalizedLocal mem form _ _ _ _ _ _ _ => cases same_node unique K mem; cases form
  intro v k run
  cases run with
  | intro mem success _ =>
    cases same_node unique I mem
    exact success.index_excludes_keyType baseAgrees keyAgrees (.bool true) mismatch
  | generalizedLocal mem form _ _ _ _ _ _ _ => cases same_node unique I mem; cases form

/-- The old whole-list test fails on the selected edge. The signature test
reports the middle ID. No derivation of the raw call can report the edge ID. -/
example (p : Program) (s : TypedSource) (env : Environment) (h : Heap)
    (callee : ExpressionId) (template : DeclarationInstantiation) (goal : ProgramPredicate) :
    let c := Context.ofSignatures p.signatures
    let edge : CoercionStep := {requirement := ⟨0⟩, source := .unit, target := .word}
    let ids : List RequirementId := [⟨0⟩, ⟨1⟩]
    let form := ExpressionForm.call callee [] (.declaration {template with predicates := [goal]})
    RequirementsFault c [] ids [goal] ⟨0⟩ ∧
      ExpressionFormFaults p c [] s env h form ids [edge] (.unsatisfiedRequirement ⟨1⟩) h ∧
      ∀ k, ¬ ExpressionFormFaults p c [] s env h form ids [edge] (.unsatisfiedRequirement ⟨0⟩) k := by
  intro c edge ids form
  have missing (id : RequirementId) : RequirementUnavailable c [] id :=
    .missing (by intro row member; cases member)
  have layout : DirectCallSignatureLayout ids [edge] [⟨1⟩] :=
    .intro (selected := [edge]) (contextual := []) rfl rfl
  have bad : RequirementsFault c [] [⟨1⟩] [goal] ⟨1⟩ := .head (missing _)
  refine ⟨.head (missing _), .directRequirements .nil layout bad, ?_⟩
  intro k failed
  dsimp only [form] at failed
  cases failed with
  | directArguments _ _ children => cases children
  | directRequirements _ other fault =>
    have member := (other.signature_perm layout).mem_iff.mp fault.failed_requirement.1
    simp at member
  | directApply _ produced _ =>
    exact produced.excludes_signature_fault (by simp [RequirementIdsUnique, c, Context.ofSignatures]) layout bad

/-- A selected coercion with no ledger row precedes a closed signature
requirement. The raw call runs an ordinary unit body. Its old whole-list
diagnostic is possible, and every signature-fault receipt is excluded.
Swapping the two IDs makes the old whole-list test safe and the signature fault. -/
example (template : ProgramFunctionSignature) (span : Syntax.SourceSpan) (env : Environment) (h : Heap) :
    ∃ p c d s callee inst ids path, RequirementIdsUnique c ∧ d.Covers c ∧
      RequirementsFault c d ids inst.predicates ⟨0⟩ ∧
      ExpressionFormEvaluates p c d s env h (.call callee [] (.declaration inst)) ids path .unit h ∧
      (∀ signature failed, DirectCallSignatureLayout ids path signature →
        ¬ RequirementsFault c d signature inst.predicates failed) ∧
      ∃ swappedIds swappedPath, (∀ failed, ¬ RequirementsFault c d swappedIds inst.predicates failed) ∧
        ExpressionFormFaults p c d s env h (.call callee [] (.declaration inst)) swappedIds swappedPath
          (.unsatisfiedRequirement ⟨0⟩) h := by
  let goal := ProgramSignatures.builtinIntPredicate .word
  let a : RequirementId := ⟨0⟩
  let b : RequirementId := ⟨1⟩
  let edge : CoercionStep := {requirement := a, source := .unit, target := .word}
  let sig := {template with parameters := [], scheme := ⟨[], [goal], .function .unit .unit⟩}
  let sg : ProgramSignatures := ⟨[sig], [], [], [], [], []⟩
  let empty : TypedSource := ⟨sig.id, [], [], []⟩
  let fn : FunctionDefinition := ⟨{
    owner := sig.id
    type := sig.scheme.body
    resultType := .unit
    source := empty
    solvedRequirements := [] }⟩
  let p : Program := ⟨sg, [fn], []⟩
  let row : SolvedRequirement := ⟨b, goal, .assumption goal⟩
  let c := {Context.ofSignatures sg with assumptions := [goal], solvedRequirements := [row]}
  let tree := TraitEvidence.implementation goal (.builtin .intWord) []
  let d : EvidenceEnvironment := [(goal, tree)]
  let inst : DeclarationInstantiation := ⟨sig.id, [], sig.scheme.body, [goal], [], sig.returnComptime⟩
  let callee := node sig.id span 0 inst.type (.reference "f" (.declaration inst))
  let s : TypedSource := ⟨sig.id, [], [], [.expression callee]⟩
  have head : ImplHeadInstantiates ProgramSignatures.builtinIntWordRule goal [] :=
    .intro ⟨[], []⟩ ⟨ParameterSubstitution.exact_empty, ExactSubstitution.empty⟩ rfl rfl
  have closed : EvidenceValid [] sg.resolutionRules goal tree :=
    .implementation (.head _) rfl head .nil
  have produces : RequirementProducesEvidence c d b goal tree :=
    .intro (requirement := row) ⟨.head _, rfl⟩ rfl (.assumption _)
      (.intro (.intro (.assumption _) (.assumption (.head _)))) (.assumption .head) closed
  have spine : RequirementsProduceEnvironment c d [b] [goal] d := .cons produces .nil
  have valid (ctx : SourceSemantics.Context) (member : sig ∈ ctx.signatures.functions) :
      SourceSemantics.DeclarationInstantiation.Valid ctx inst :=
    .intro sig member rfl ⟨.nil, .nil⟩ (by simp [ParameterSubstitution.RangeWellFormed, inst]) rfl rfl rfl rfl
  let body : BodyInstance := ⟨declarationContext sg sig.id [] [goal] [], empty, .unit⟩
  have instanceOf : FunctionInstantiates p inst body :=
    .intro (signature := sig) (definition := fn) (.head _) (.head _) rfl rfl (valid _ (.head _)) rfl rfl rfl
  have covers : d.Covers body.context := ⟨spine.valid, spine.supplies⟩
  have invoke : BodyInvokes p body d h [] .unit h :=
    .unit covers rfl .nil (.nil _) (.nil _ _) .nil ⟨[], rfl⟩
  have ledger : RequirementIdsUnique c := by simp [RequirementIdsUnique, c]
  have missing : RequirementMissing c a := by
    intro r mem
    cases List.mem_singleton.mp mem
    decide
  have success : ExpressionFormEvaluates p c d s env h (.call callee.id [] (.declaration inst))
      [a, b] [edge] .unit h :=
    .directCall (calleeNode := callee) ⟨.head _, rfl⟩ rfl rfl rfl (valid _ (.head _)) .nil
      (.intro (selected := [edge]) (contextual := []) (signatureRequirements := [b]) rfl rfl spine)
      (.global instanceOf rfl covers invoke)
  let swapped := {edge with requirement := b}
  refine ⟨p, c, d, s, callee.id, inst, [a, b], [edge], ledger, ⟨spine.valid, spine.supplies⟩,
    .head (.missing missing), success, (fun _ _ layout fault => success.direct_excludes_requirements ledger layout fault),
    [b, a], [swapped], ?_, .directRequirements .nil
      (.intro (selected := [swapped]) (contextual := []) (signature := [a]) rfl rfl) (.head (.missing missing))⟩
  intro failed fault
  cases fault with
  | head unavailable => exact produces.excludes_unavailable ledger unavailable
  | tail _ tail => cases tail

end Solcore.Test.RawFormExclusion
