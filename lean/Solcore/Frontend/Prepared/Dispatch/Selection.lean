import Solcore.Frontend.Prepared.Dispatch.Runtime

/-! Connect ground runtime descriptors to the source checker's trait search. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Dispatch

open SourceInference

/-- A callable row comes from the prelude at the callback's declared arity.
Every other premise uses the visible implementation catalog and its normal priority.
The join can also pass its contextual selection service directly to `runtimeBody`. -/
def selectRuntime (ctx : Context) (invokable : Resolved.DeclarationId)
    (atArity : Nat → Option ProgramImplId) : Select := fun callbacks goal => do
  let rules := ctx.signatures.resolutionRules
  let matchRule (rule : ProgramImplRule) (g : ProgramPredicate) := do
    guard (rule.head.trait == g.trait)
    if g.trait == .declaration invokable then
      let [arity] := ((callbacks.filter (·.scheme.body == g.subject)).map (·.parameters.length)).eraseDups | none
      guard (atArity arity == some rule.id)
    TypedTraitResolution.matchImplHead? rule g
  let base := TypedTraitResolution.programOfRules rules ctx.assumptions
  let blocks := fun (g : ProgramPredicate) => rules.any fun r =>
    r.head.trait == g.trait && !r.isDefault && TypedTraitResolution.headCanUnify r g
  let resolver := { base with matchHead := matchRule, blocksDefaults := blocks }
  match (TraitResolution.resolve resolver ctx.traitDepth goal).outcome with
  | .success e => return .implementation e
  | .noSolution => throw (.unresolved "no visible RunContract.exec dictionary for the generated descriptors")
  | .inconclusive why => throw (.unresolved s!"RunContract.exec selection: {repr why}")

end Solcore.Frontend.Prepared.Dispatch
