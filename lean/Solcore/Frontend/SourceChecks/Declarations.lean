import Solcore.Frontend.SourceChecks.Bindings

/-! Checks of a declaration as written, before its signature is formed: the lists that bind
names in it and in its methods and members. -/
namespace Solcore.Frontend.SourceChecks
open Syntax

def checkTypeParameterList (names : List Identifier) : List Diagnostic :=
  checkNameList "type parameter list" names

def genericNames (parameters : Option GenericParameters) : List Identifier :=
  (parameters.map (·.elements.toList)).getD []

/-- A function's or method's type parameter list, then its parameter list. -/
def checkSignatureLists (signature : FunctionSignature) : List Diagnostic :=
  checkTypeParameterList (genericNames signature.genericParameters) ++
    checkParameterList signature.parameters

/-- The type parameter list of a type alias or of an enum or struct. -/
def checkTypeDeclarationLists : TopItemValue → List Diagnostic
  | .typeAlias a => checkTypeParameterList ((a.value.parameters.map (·.elements)).getD [])
  | .enum e => checkTypeParameterList (genericNames e.value.parameters)
  | _ => []

/-- Every parameter list and type parameter list of a declaration and of its methods and members,
in source order, as upstream checks each list that binds names (`check_list_names`). This entry
covers bodyless trait headers as well as executable declarations. -/
def checkDeclarationParameters (item : TopItem) : List Diagnostic :=
  match item.value with
  | .function f => checkSignatureLists f.value.signature
  | .trait t => checkTypeParameterList t.value.genericParameters.elements.toList ++
      t.value.methods.flatMap fun m => checkSignatureLists m.value.signature
  | .impl i => checkTypeParameterList (genericNames i.value.genericParameters) ++
      i.value.methods.flatMap fun m => checkSignatureLists m.value.declaration.value.signature
  | .contract c => checkTypeParameterList (genericNames c.value.genericParameters) ++
      c.value.members.flatMap fun m => match m.value with
    | .function f => checkSignatureLists f.value.signature
    | .constructor f => checkParameterList f.value.parameters
    | .fallback f => checkParameterList f.value.parameters
    | .typeAlias a => checkTypeDeclarationLists (.typeAlias a)
    | .enum e => checkTypeDeclarationLists (.enum e)
    | _ => []
  | value => checkTypeDeclarationLists value

end Solcore.Frontend.SourceChecks
