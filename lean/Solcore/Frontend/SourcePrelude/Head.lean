import Solcore.Frontend.ProgramSignatures

namespace Solcore.Frontend.SourcePrelude.Callable
open TypeSystem

/-- The native synthetic module reserves an identity for each selected arity. -/
def dictionaryId (trait : Resolved.DeclarationId) (arity : Nat) : Resolved.DeclarationId :=
  {trait with declarationIndex := trait.declarationIndex + 2 + arity}

/-- The ordinary invocation predicate at a declaration's arity. -/
def head (trait owner : Resolved.DeclarationId) (arity : Nat) : ProgramPredicate :=
  let packed := Ty.productMany ((List.range arity).map fun i => .parameter ⟨owner,i⟩)
  let result := Ty.parameter ⟨owner,arity⟩
  ⟨.declaration trait, .function packed result, [packed,result]⟩

end Solcore.Frontend.SourcePrelude.Callable
