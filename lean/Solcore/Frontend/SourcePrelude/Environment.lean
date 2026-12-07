import Solcore.Frontend.StandardReach
import Solcore.Frontend.SourceTypeIdentity

namespace Solcore.Frontend.SourcePrelude

/-- Source heads of the native prelude. Keeping the existing builtin sum module
and its first declaration preserves sum identities in all checked source types. -/
private def heads : String := builtinSumSource ++ "
trait invokable<self, args, ret> {
    function invoke(self: self, args: args) returns (ret);
}
trait Str<self> {
    function fromString(s: string) returns (self);
}
import { string } from std;
"

/-- Add the ordinary prelude trait declarations to the full-source environment.
Their qualified public names are supplied by the prelude publisher. -/
def prepareEnvironment (environment : ProgramEnvironment) : Except String ProgramEnvironment := do
  if environment.profile != .fullSource then return environment
  let source ← (StandardReach.parseStandard ⟨builtinSumPath ++ ".solc", heads⟩).mapError reprStr
  let sources := environment.modules.filterMap fun m =>
    if isBuiltinSumModule m.id then none else some m.source
  let result ← (buildProgramEnvironment (sources ++ [source])).mapError reprStr
  return {result with profile := environment.profile, sourceEntry? := environment.sourceEntry?}

end Solcore.Frontend.SourcePrelude
