import Solcore.Prove.Std.Laws

namespace Solcore.Prove.Tactic.Test.Library
open StdLaws Lean Elab Command

run_cmd
  if (← getEnv).contains `Sol.Main.program then
    throwError "importing std's laws also loaded the application"

#print axioms mapSize_law
#print axioms identityRep_law
#print axioms storageRep_law
#print axioms clearSlots_law
#print axioms UnitOrWord.law
#print axioms RepInt8.law
#print axioms int8_fromInteger_entry
#print axioms int8_fromInteger_returns
#print axioms int8_fromInteger_reverts
#print axioms checkedIntegerWord_law
#print axioms and_law
#print axioms PairGt.law
#print axioms dispatch_fault
#print axioms call_answer
end Solcore.Prove.Tactic.Test.Library
