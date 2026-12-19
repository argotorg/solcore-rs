import Solcore.Frontend.StandardReach
import Solcore.Frontend.SourceTypeIdentity

namespace Solcore.Frontend.SourcePrelude

/-- Source heads of the native prelude. Keeping the existing builtin sum module
and its first declaration preserves sum identities in all checked source types. -/
private def preludeHeads : String := builtinSumSource ++ "
trait invokable<self, args, ret> {
    function invoke(self: self, args: args) returns (ret);
}
"

/-- `Str` converts from std's `string`, so it is declared only beside std's `string`. -/
private def stringHeads : String := "trait Str<self> {
    function fromString(s: string) returns (self);
}
import { string } from std;
"

/-- Whether std's root module declares `string`. A program loaded with only the std
declarations it reaches can lack it, and then has no string literal to type. -/
def declaresStdString (environment : ProgramEnvironment) : Bool :=
  (environment.typesNamed "string").any fun d =>
    d.id.moduleId.library == .standard && d.id.moduleId.path.render == "std"

/-- Add the ordinary prelude trait declarations to the full-source environment.
Their qualified public names are supplied by the prelude publisher. -/
def prepareEnvironment (environment : ProgramEnvironment) : Except String ProgramEnvironment := do
  if environment.profile != .fullSource then return environment
  let heads := if declaresStdString environment then preludeHeads ++ stringHeads else preludeHeads
  let source ← (StandardReach.parseStandard ⟨builtinSumPath ++ ".solc", heads⟩).mapError reprStr
  let sources := environment.modules.filterMap fun m =>
    if isBuiltinSumModule m.id then none else some m.source
  let result ← (buildProgramEnvironment (sources ++ [source])).mapError reprStr
  return {result with profile := environment.profile, sourceEntry? := environment.sourceEntry?}

end Solcore.Frontend.SourcePrelude
