import Solcore.Prove.Load.Native
import Solcore.Prove.Load.SourcePrelude.Data

namespace Solcore.Prove.Load.SourcePrelude
open Lean Elab Command Frontend

/-- Form the rule view before checking bodies and pinning native method headers. -/
def prepareSignatures (base : Loaded) (source : ProgramSignatures) : CommandElabM ProgramSignatures := do
  let inherited := (← Load.prefixEntries (some base)).toList.flatMap fun lib =>
    lib.implementations.toList.map Prod.snd
  return withInheritedImplementations inherited source

/-- Publish a source layer with the invocation dictionaries its checked evidence selected.
The common publisher supplies all inherited manifests before checking admission. -/
def publishChecked (id : Ident) (info : FragmentInfo) (checked : CheckedProgram)
    (base : Loaded) (directory : Option System.FilePath := none) : CommandElabM Unit :=
  Load.publishChecked id info checked (some base) directory fun fragment inherited =>
    extendFragment fragment (inherited.toList.flatMap (·.ids.toList))

end Solcore.Prove.Load.SourcePrelude
