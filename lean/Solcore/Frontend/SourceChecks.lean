import Solcore.Frontend.SourceChecks.AssemblyBindings
import Solcore.Frontend.SourceChecks.ComptimeAssignment
import Solcore.Frontend.SourceChecks.ComptimeValues
import Solcore.Frontend.SourceChecks.GeneratedNames
import Solcore.Frontend.SourceChecks.Declarations
import Solcore.Frontend.SourceChecks.Mark
import Solcore.Frontend.SourceChecks.DefiniteAssignment
import Solcore.Frontend.SourceChecks.WholeMapping
import Solcore.Frontend.SourceInference.Program

/-! Entry points for the full-source body checker. Keep the written syntax through inference
so that diagnostics and flow use the original binders and places. -/
namespace Solcore.Frontend.SourceChecks
open Syntax SourceInference

/-- A contract's field types are the outer roots for indexed uses. -/
def beforeInference (ctx : Context) (source : FunctionDecl) (tree : Action)
    (fields : List (String × TypeSystem.Ty) := []) : List Diagnostic :=
  checkPatternBindings ctx tree ++ checkComptimeInitializers ctx source tree ++
    checkAssemblyAndNames ctx source tree ++ ComptimeAssignment.check ctx source tree none ++
    WholeMapping.indices ctx source tree fields

def afterInference (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : TypedSource) :
    List Diagnostic :=
  DefiniteAssignment.check ctx source tree typed ++ WholeMapping.check ctx.environment tree typed ++
    ComptimeAssignment.check ctx source tree (some typed) ++
    ComptimeValues.check ctx source tree typed

end Solcore.Frontend.SourceChecks
