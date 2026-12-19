import Solcore.Frontend.SourceChecks.Singleton
import Solcore.SourceSemantics.CaptureBinders

/-! Elaborate singleton initializers at the final inferred binder type. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

private abbrev Complete := StateT State (Except Error)

private def completeLocal (context : Context) (span : Syntax.SourceSpan) (binder : TypedBinder) :
    Complete (Option ExpressionId) := do
  let type := binder.scheme.body
  unless type.freeVariables.isEmpty do
    throw (.unsupportedStatement s!"unknown type of uninitialized local {binder.name}")
  let some form ← (SourceChecks.Singleton.initializer type context.signatures.dataType?).mapError
      Error.unsupportedStatement | return none
  let (id, state) := (← get).allocateExpressionId
  set (state.recordNode (.expression {id, span, type, form}))
  return some id

private def completeItem (context : Context) (span : Syntax.SourceSpan) : ForItemForm → Complete ForItemForm
  | .letDecl binder none => return .letDecl binder (← completeLocal context span binder)
  | item => pure item

private def completeNode (context : Context) (declarations : Std.HashMap Nat (Nat × TypeSystem.Ty)) : Node → Complete Node
  | .statement node => do
    let form ← match node.form with
      | .letDecl binder none => pure (.letDecl binder (← completeLocal context node.span binder))
      | .forLoop init cond post body => pure (.forLoop (← init.mapM (completeItem context node.span))
          cond (← post.mapM (completeItem context node.span)) body)
      | .assembly ids b =>
        liftM ((AssemblyCaptures.finalize declarations ids b context.environment.profile).mapError Error.unsupportedStatement)
      | form => pure form
    return .statement {node with form}
  | node => pure node

def completeLocals (context : Context) (state : State) : Except Error State := do
  let binders := SourceSemantics.CaptureBinders.declaredBinders (state.toTypedSource [])
  let ordered := binders.mergeSort fun a b => a.id.binderIndex ≤ b.id.binderIndex
  let declarations := Std.HashMap.ofList (ordered.zipIdx.map fun (b, i) => (b.id.binderIndex, i, b.scheme.body))
  let (nodes, after) ← (state.nodes.mapM (completeNode context declarations)).run {state with nodes := []}
  return {after with nodes := nodes ++ after.nodes}

end Solcore.Frontend.SourceInference.Detail
