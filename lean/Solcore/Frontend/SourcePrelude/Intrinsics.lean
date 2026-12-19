import Solcore.Frontend.SourceInference.TypedIR

namespace Solcore.Frontend.SourcePrelude
open SourceInference

/-- The five designated definitions in the root standard module. Each producer
checks the defining declaration's identity before assigning the primitive. -/
def stringIntrinsic? : String → Option StringPrim
  | "concatLit" => some .concat
  | "strlenLit" => some .length
  | "keccakLit" => some .keccak
  | "keccakWordLit" => some .keccakWord
  | "revertLit" => some .revert
  | _ => none

end Solcore.Frontend.SourcePrelude
