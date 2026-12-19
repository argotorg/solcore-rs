import Solcore.Prove.Comparison.Footprint

namespace Comparison.Controls
open Solcore Solcore.Evm Solcore.Core

def before : State := {}
def after := sstore (Word.ofNatModulo 37) (Word.ofNatModulo 1) before

example : reprStr before = reprStr after := rfl
example : ([0, 1, 2, 3, 31, 32, 36, 38, 64] : List Nat).all (fun n =>
    before.storage (.ofNatModulo n) == after.storage (.ofNatModulo n)) := by decide

theorem offSample : before ≠ after := by
  intro h
  have same := congrArg (fun s : State => s.storage (Word.ofNatModulo 37)) h
  exact (by decide : before.storage (.ofNatModulo 37) ≠ after.storage (.ofNatModulo 37)) same

end Comparison.Controls
