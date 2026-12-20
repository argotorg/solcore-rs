import Solcore.Prove.Load.Basic
import Solcore.Evm.Yul.Decode
import Solcore.Frontend.SourceInference.AssemblyCaptures

/-! Source binders in a decoded Yul block and their positions in the assembly statement. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Solcore.Evm.Yul

namespace Assembly

def statement (owner : Resolved.DeclarationId) (types : Std.HashMap Nat TypeSystem.Ty)
    (parameters : Nat) (json : Lean.Json) (profile : Frontend.SourceProfile := .compiler)
    (sourceNames : List String := []) : D Frontend.SourceInference.StatementForm := do
  let block ← (Block.ofJson? parameters json).mapError fun message => .form s!"assembly: {message}"
  (Frontend.SourceInference.AssemblyCaptures.statement owner types block profile sourceNames).mapError .form

end Assembly
end Solcore.Prove.Load
