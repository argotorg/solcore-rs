import Solcore.Prove.Load.SourcePrelude.Data
import Solcore.Prove.Load.Admission

namespace Solcore.Prove.Load.SourcePrelude

open Lean Elab Command in
elab "solcore_load_source_prelude " ns:ident : command => do
  publish ns fragment none
  certify ns

end Solcore.Prove.Load.SourcePrelude
