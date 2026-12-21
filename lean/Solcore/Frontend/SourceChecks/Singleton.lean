import Solcore.Frontend.SourceInference.Expression

namespace Solcore.Frontend.SourceChecks.Singleton

open SourceInference TypeSystem

/-- The expression that an uninitialized declaration of this resolved type denotes.
The lookup uses the producer's own declaration identities and constructor catalog. -/
def initializer (type : Ty) (lookup : Resolved.DeclarationId → Option ProgramDataSignature) :
    Except String (Option ExpressionForm) := do
  if type == .unit then return some (.tuple [])
  let some (id, args) := Detail.nominalTypeParts? type | return none
  let some data := lookup id | return none
  let [ctor] := data.constructors | return none
  unless ctor.payloadTypes.isEmpty do return none
  unless data.id == id && args.length == data.parameters.length do
    throw s!"a constructor of {data.name} at a type that is not that adt's"
  let inst : DataConstructorInstantiation := ⟨ctor.id, data.parameters.zip args, [], type⟩
  return some (.constructor inst [])

end Solcore.Frontend.SourceChecks.Singleton
