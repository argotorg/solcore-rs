import Solcore.Prove.Determinism.FaultAdmission

/-! Strict admission of mapping reads and direct calls with a coerced result. -/
namespace Solcore.Prove.Determinism.Test.RawForms

open Frontend Frontend.SourceInference SourceSemantics

private def decl (n : Nat) : Resolved.DeclarationId := ⟨⟨.main, ⟨[⟨"raw", by decide⟩], by decide⟩⟩, n⟩
private def owner := decl 0
private def span : Syntax.SourceSpan := ⟨⟨.main, "raw.sol"⟩, 0, 0⟩

private def node (n : Nat) (ty : TypeSystem.Ty) (form : ExpressionForm) : ExpressionNode :=
  { id := ⟨⟨owner, n⟩⟩, span, type := ty, form }

private def body (inputs : List TypedBinder) (argType : TypeSystem.Ty)
    (left right result : ExpressionNode) (rows : List SolvedRequirement) : BodyDefinition :=
  let ret : StatementNode := ⟨⟨⟨owner, 3⟩⟩, span, .unit, .returnStmt (some result.id)⟩
  { owner, type := .function argType result.type, resultType := result.type, solvedRequirements := rows,
    source := ⟨owner, inputs, [.statement ret.id],
      [.expression left, .expression right, .expression result, .statement ret]⟩ }

private def key := node 1 .bool (.reference "true" (.builtinBoolean true))

private def mappingRead : BodyDefinition :=
  let ty := TypeSystem.Ty.mapping .bool .word
  let table : TypedBinder := { id := ⟨owner, 0⟩, name := "table", scheme := .mono ty }
  let base := node 0 ty (.reference table.name (.local table.id))
  body [table] ty base key (node 2 .word (.index base.id key.id)) []

private def mixedCall : BodyDefinition :=
  let goal := ProgramSignatures.builtinIntPredicate .word
  let inst : Frontend.SourceInference.DeclarationInstantiation :=
    { declaration := decl 1, parameterSubstitution := [], type := .function .bool .word, predicates := [goal] }
  let callee := node 0 inst.type (.reference "callee" (.declaration inst))
  let step : CoercionStep := { requirement := ⟨1⟩, source := .word, target := .integer }
  let coercion : ProgramPredicate := ⟨.declaration (decl 2), step.source, [step.target]⟩
  let raw := node 2 .integer (.call callee.id [key.id] (.declaration inst))
  body [] .unit callee key { raw with requirements := [⟨0⟩, step.requirement], coercions := [step] }
    [⟨⟨0⟩, goal, .assumption goal⟩, ⟨step.requirement, coercion, .assumption coercion⟩]

example : @definitionOK .withFaults mappingRead := rfl
example : @definitionOK .withFaults mixedCall := rfl

end Solcore.Prove.Determinism.Test.RawForms
