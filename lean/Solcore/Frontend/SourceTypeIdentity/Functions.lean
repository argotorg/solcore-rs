import Solcore.Frontend.SourceTypeIdentity

namespace Solcore.Frontend

/-- The unique defining row of a standard function such as std's panic or word shifts.
Use the caller's ordinary import lookup to resolve a source reference first. -/
def ProgramEnvironment.standardFunction? (environment : ProgramEnvironment)
    (modulePath : List String) (name : String) : Option ProgramDeclaration := do
  let owner ← standardModuleId? modulePath
  ProgramEnvironment.uniqueDeclaration? (environment.localValuesNamed owner name)

end Solcore.Frontend
