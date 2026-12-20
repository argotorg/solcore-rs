import Solcore.Prove.Eval.Evaluator
import Solcore.Prove.Load.Basic

/-! A focused capture observation for the comparison corpus. The snapshot and closure
creation carry proofs of the existing source judgments. The declaration, argument,
receiver and closure body execute with the source evaluator. -/

namespace Comparison
open Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic Solcore.Prove

private structure Snapshot (source : TypedSource) (env : Environment) (before : Heap) where
  bindings : Environment
  heap : Heap
  valid : EnvironmentCopies source env before bindings heap

private def snapshot (source : TypedSource) (before : Heap) :
    (env : Environment) → Option (Snapshot source env before)
  | [] => some ⟨[], before, .nil _⟩
  | (id, loc) :: rest => do
    match hc : CaptureBinders.copiedBinder? source id with
    | none =>
      let next ← snapshot source before rest
      return ⟨(id, loc) :: next.bindings, next.heap, .shared hc next.valid⟩
    | some _ =>
      match hread : Eval.readCell? before loc with
      | none => none
      | some cell => do
        let next ← snapshot source {before with cells := before.cells ++ [cell]} rest
        return ⟨(id, ⟨before.cells.length⟩) :: next.bindings, next.heap,
          .copied hc (Eval.readCell?_sound hread) .append next.valid⟩

private structure LambdaValue (frame : Eval.Frame) (before : Heap) (node : ExpressionNode) where
  function : Closure
  heap : Heap
  valid : ExpressionFormEvaluates frame.program frame.context frame.evidence frame.source
    frame.environment before node.form node.requirements node.coercions (.closure function) heap

private def close (frame : Eval.Frame) (before : Heap) (node : ExpressionNode) :
    Option (LambdaValue frame before node) := do
  match hf : node.form with
  | .lambda ps ret body =>
    let copies ← snapshot frame.source before frame.environment
    if h : node.requirements = [] ++ coercionRequirementIds node.coercions then
      return ⟨⟨ps, ret, body, frame.source, copies.bindings, frame.context, frame.evidence⟩,
        copies.heap, hf ▸ ExpressionFormEvaluates.lambda h copies.valid⟩
    else none
  | _ => none

/-- Inspect a captured read in a nullary body consisting of a declaration, a unary
closure over it, and a return of the closure applied to one argument. The caller records
the value read in the closure alongside the result of the whole-function evaluator. -/
def capturedRead? (p : Program) (b : BodyInstance) (evidence : EvidenceEnvironment)
    (initial : Heap) : Option Value := do
  guard b.source.inputs.isEmpty
  let [initId, getId, returnId] ← Eval.statementRoots? b.source.roots | none
  let .letDecl localBinder (some _) := (← b.source.lookupStatement? initId).form | none
  let frame : Eval.Frame := ⟨p, b.context, evidence, b.source, []⟩
  let (.ok (ctx, .fallthrough env), initialized) ← (Eval.evalStatement frame initId).outcome initial | none
  let .letDecl binder (some lambdaId) := (← b.source.lookupStatement? getId).form | none
  let withLocal := {frame with context := ctx, environment := env}
  let lambda ← close withLocal initialized (← b.source.lookupExpression? lambdaId)
  let closureCtx ← Eval.extendBinder? b.source.owner ctx binder
  let allocation := Eval.allocate binder.scheme.body (some (.closure lambda.function))
  let (.ok loc, withClosure) ← allocation.outcome lambda.heap | none
  let caller := {withLocal with context := closureCtx, environment := (binder.id, loc) :: env}
  let .returnStmt (some callId) := (← b.source.lookupStatement? returnId).form | none
  let (receiver, argument) ← match (← b.source.lookupExpression? callId).form with
    | .call callee [arg] (.indirect _) => some (callee, arg)
    | .methodCall trait "invoke" [] [callee, arg] => do
      guard (trait.moduleId == Load.externalModule "prelude" rfl)
      guard ((← p.signatures.trait? trait).name == "invokable")
      pure (callee, arg)
    | _ => none
  let .reference _ (.local id) := (← b.source.lookupExpression? receiver).form | none
  guard (id == binder.id)
  let (.ok (.closure c), receiverHeap) ← (Eval.evalExpression caller receiver).outcome withClosure | none
  let (.ok arg, argsHeap) ← (Eval.evalExpression caller argument).outcome receiverHeap | none
  let [innerReturn] := c.body | none
  let .returnStmt (some read) := (← c.source.lookupStatement? innerReturn).form | none
  let .reference _ (.local captured) := (← c.source.lookupExpression? read).form | none
  guard (captured == localBinder.id)
  let entry ← snapshot c.source argsHeap c.captured
  let callCtx ← Eval.extendBinders? c.source.owner c.context c.parameters
  let (.ok bindings, bound) ← (Eval.allocateBinders entry.bindings c.parameters [arg]).outcome entry.heap | none
  let call : Eval.Frame := ⟨p, callCtx, c.evidence, c.source, bindings⟩
  let (.ok (_, .returned value), _) ← (Eval.evalFunctionStatements call c.body).outcome bound | none
  return value

end Comparison
