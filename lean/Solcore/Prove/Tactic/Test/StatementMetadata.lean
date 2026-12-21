import Solcore.Prove.Comparison.Footprint
import Solcore.Prove.Determinism.Specialization
import Solcore.Prove.Eval.Survey
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native
import Solcore.Prove.Project.Entry.Prepare
import Solcore.Prove.Project.Load
import Solcore.Prove.Tactic.Loop

/-! Check the proving layer's theorem statements for metadata that can survive rewriting
(`Tactic.Attr`). -/
namespace Solcore.Prove.Tactic.Test
open Lean Elab Command

run_cmd
  let header := (← getEnv).header
  for modName in header.moduleNames, data in header.moduleData do
    unless Name.isPrefixOf `Solcore.Prove modName do continue
    if modName.components.contains `Test then continue
    for decl in data.constants do
      let .thmInfo thm := decl | continue
      if thm.name.isInternalDetail then continue
      if (thm.type.find? Expr.isMData).isSome then
        logError m!"Remove metadata from the statement of {thm.name} by giving each `match` \
          on a non-variable an explicit motive."

end Solcore.Prove.Tactic.Test
