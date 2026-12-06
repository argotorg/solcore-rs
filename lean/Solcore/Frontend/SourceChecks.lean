import Solcore.Frontend.SourceChecks.Mark
import Solcore.Frontend.SourceChecks.DefiniteAssignment
import Solcore.Frontend.SourceChecks.WholeMapping
import Solcore.Frontend.SourceInference.Program

/-! Entry points for the full-source body checker. Keep the written syntax through inference
so that diagnostics and flow use the original binders and places. -/
namespace Solcore.Frontend.SourceChecks
open Syntax SourceInference

def checkAssembly (tree : Action) : List Diagnostic :=
  tree.collect (fun inLoop a => match a with
    | .assembly body => Assembly.check body inLoop
    | _ => []) false

/-- Fields supplied by the enclosing contract are their declared value types. -/
def beforeInference (ctx : Context) (source : FunctionDecl) (tree : Action)
    (fields : List (String × TypeSystem.Ty) := []) : List Diagnostic :=
  let mapping := if tree.any (fun x => match x with | .place .. => true | _ => false) then
    WholeMapping.checkDeclaredPlaces ctx tree (WholeMapping.rootsFor ctx source fields) else []
  checkPatternBindings ctx tree ++ checkComptimeInitializers ctx source tree ++ checkAssembly tree ++ mapping

def afterInference (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : TypedSource) :
    List Diagnostic :=
  DefiniteAssignment.check ctx source tree typed ++ WholeMapping.check ctx.environment tree typed

end Solcore.Frontend.SourceChecks
