import Solcore.Prove.Std.Laws.Pure

namespace Solcore.Prove.Tactic.Test.Pure
open StdLaws SourceSemantics Dynamic Eval

example (b : Bool) (s : Evm.State) :
    Returns Sol.Std.program (NotB.body Sol.Std.program) [] [.bool b] s (.bool (!b)) s := by
  solcore_result NotB

#print axioms not_law
#print axioms tobool_law
#print axioms eq_law
#print axioms ne_law
#print axioms not_returns
#print axioms tobool_returns
#print axioms eq_returns
#print axioms ne_returns

end Solcore.Prove.Tactic.Test.Pure
