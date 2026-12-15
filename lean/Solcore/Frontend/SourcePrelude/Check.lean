import Solcore.Frontend.SourceInference.Program
import Solcore.Frontend.SourcePrelude.Prepare

namespace Solcore.Frontend.SourcePrelude
open SourceInference TypeSystem

/-- Check a full-source function or an implementation method in the prepared environment.
Use the ordinary full-source local and assembly checker for its statements, after the
written body's source checks and operator elaboration (`prepareFullSourceSignature`). -/
def checkFunctionBody (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (signature : ProgramFunctionSignature) (fuel : Nat := 1024) : Except Error CheckedFunction := do
  if environment.profile != .fullSource then
    return ← SourceInference.checkFunctionBody environment signatures signature fuel
  let signature ← prepareFullSourceSignature environment signatures signature fuel
  if let some op := Strings.intrinsic? environment signature then
    return ← Strings.wrapper environment signature op
  let aliases := Callable.aliases environment
  let (statements, sites) := Prepare.body fuel signatures aliases signature
  let inferBody (context : Context) (_ : List Syntax.Statement) (expected : Ty) (state : State) := do
    let start := Prepare.start sites context state
    let block ← @Detail.inferStatementsFuel ⟨true⟩ fuel (Callable.candidateContext context) statements expected start
    let state ← Prepare.finish context sites block.state
    Prepare.checkApplications aliases signatures signature
      (state.toTypedSource (block.statements.map NodeId.statement)) sites
    return {block with state}
  let finish (context : Context) (type : Ty) (state : State) (roots : List NodeId) := do
    let state ← Callable.constrain context state
    let state ← Strings.finish context (Detail.fixWeakArguments context state)
    let (state, selections) ← Callable.finish context signature state roots sites.lambdas
    finalizeFullSource context type state roots (Callable.solve selections)
  let body ← checkFullSourceFunctionBodyWith environment signatures signature fuel inferBody finish
  Callable.validate aliases signatures signature body.typedBody sites.lambdas
  return body

end Solcore.Frontend.SourcePrelude
