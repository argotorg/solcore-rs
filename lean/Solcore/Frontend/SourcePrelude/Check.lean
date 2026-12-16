import Solcore.Frontend.SourceInference.Program
import Solcore.Frontend.SourcePrelude.Prepare

namespace Solcore.Frontend.SourcePrelude
open SourceInference TypeSystem

/-- Statements checked before a body's own, with the same solver, occurrence inventory and
ledger. The hook returns its statements' ids, in order; the checker then makes the body's
parameters visible again, whatever lexical scope the hook left, and puts those ids first among
the checked body's roots. -/
abbrev Leading := Context → State → Except Error (List StatementId × State)

/-- A step on a body's state after its type is unified with the declared one and before the
body is finished. -/
abbrev Guide := Context → State → Except Error State

/-- Check a full-source function or an implementation method in the prepared environment.
Use the ordinary full-source local and assembly checker for its statements, after the
written body's source checks and operator elaboration (`prepareFullSourceSignature`).
`leading?` checks statements before the body's (`Leading`), `guide?` runs before the body is
finished (`Guide`); both need the full-source profile. `imports` holds the modules' import
visibility, built once by a program check (`ImportTable.build`). -/
def checkFunctionBody (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (signature : ProgramFunctionSignature) (fuel : Nat := 1024)
    (leading? : Option Leading := none) (guide? : Option Guide := none)
    (imports : ImportTable := {})
    (importsSound : ImportTable.Sound environment imports := by exact ImportTable.sound_empty) :
    Except Error CheckedFunction := do
  if environment.profile != .fullSource then
    if leading?.isSome || guide?.isSome then
      throw (.unsupportedStatement "the prelude's hooks need the full-source profile")
    return ← SourceInference.checkFunctionBody environment signatures signature fuel
  let signature ← prepareFullSourceSignature environment signatures signature fuel
  if let some op := Strings.intrinsic? environment signature then
    return ← Strings.wrapper environment signature op
  let aliases := Callable.aliases environment imports
  let (statements, sites) := Prepare.body fuel signatures aliases signature
  let inferBody (context : Context) (_ : List Syntax.Statement) (expected : Ty) (state : State) := do
    let (led, state) ← match leading? with
      | none => pure ([], state)
      | some leading => do
        let (ids, after) ← leading context state
        pure (ids, after.restoreLexicalScope state.lexicalScope)
    let start := Prepare.start sites context state
    let block ← @Detail.inferStatementsFuel ⟨true⟩ fuel (Callable.candidateContext context) statements expected start
    let state ← Prepare.finish context sites block.state
    Prepare.checkApplications aliases signatures signature
      (state.toTypedSource (block.statements.map NodeId.statement)) sites
    return {block with state, statements := led ++ block.statements}
  let finish (context : Context) (type : Ty) (state : State) (roots : List NodeId) := do
    let state ← match guide? with
      | none => pure state
      | some guide => guide context state
    let state ← Callable.constrain context state
    let state ← Strings.finish context (Detail.fixWeakArguments context state)
    let (state, selections) ← Callable.finish context signature state roots sites.lambdas
    finalizeFullSource context type state roots (Callable.solve selections)
  let body ← checkFullSourceFunctionBodyWith environment signatures signature fuel inferBody finish
    imports importsSound
  Callable.validate aliases signatures signature body.typedBody sites.lambdas
  return body

end Solcore.Frontend.SourcePrelude
