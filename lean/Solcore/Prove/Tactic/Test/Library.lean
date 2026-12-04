import Solcore.Prove.Std.Laws

namespace Solcore.Prove.Tactic.Test.Library
open StdLaws Lean Elab Command

run_cmd
  if (← getEnv).contains `Sol.Main.program then
    throwError "importing std's laws also loaded the application"

-- A callback can point the allocator at the stored free pointer itself. The length read
-- back for RETURN is then the new pointer (96).
example (s : Evm.State) (overlap : freePtr s = Core.Word.ofNatModulo 64) :
    (unitDispatchEnd s).1 = .output (Evm.readBytes (unitEncoded s).memory 96 96) := by
  have len := unitEncoded_free s
  rw [overlap] at len
  change Evm.readWord (unitEncoded s).memory 64 = Core.Word.ofNatModulo 96 at len
  simp [unitDispatchEnd, overlap, frameOutput, len,
    show (Core.Word.ofNatModulo 64).val = 64 by decide,
    show (Core.Word.ofNatModulo 64).add (Core.Word.ofNatModulo 32) = Core.Word.ofNatModulo 96 by decide,
    show (Core.Word.ofNatModulo 96).val = 96 by decide,
    show 96 ≤ Core.wordModulus by decide, show 192 ≤ Core.wordModulus by decide, UnitABI.grow]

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
#print axioms dispatch_return
#print axioms dispatch_unit_output
#print axioms dispatch_fault
#print axioms call_answer
end Solcore.Prove.Tactic.Test.Library
