import Comparison.State
import Comparison.Witness

open Lean Solcore Solcore.Evm Solcore.Core
namespace Comparison

private def terminal : Result → Except String State
  | .next _ s | .halt _ s => pure s
  | .refused op why => throw s!"unexpected {repr op} refusal {repr why}"

/-- Exercise collection on actual opcodes, including overlapping output, transfer rollback
and a changed function that has no recognized write description. -/
def checkObserver : Except String Unit := do
  let w := Word.ofNatModulo
  let init : StateInput := {
    accounts := [(w 3, {balance := w 90})], call := {address := w 3}
    memory := [(36, 41), (200, 77)], storage := [(w 200, w 42)]
    calls := [{success := true, bytes := [1, 2]}, {bytes := [3]}], gas := [w 82] }
  let (s, support) ← init.prepare
  let sized ← terminal (msize s)
  let sizeInfo ← observeState s sized support
  unless (← sizeInfo.getObjValAs? Nat "outsideCursor") == 1 do throw "msize cursor"
  unless (observeState s {s with outside.memoryGuard := w 160} support).isOk == false do
    throw "changed memory guard accepted"
  unless (observeState s {s with outside.msizeAt := fun _ => w 64} support).isOk == false do
    throw "changed msize answers accepted"
  let restored := sstore (w 200) (s.storage (w 200)) (sstore (w 200) (w 5) s)
  let unchanged ← observeState s restored support
  unless (← unchanged.getObjVal? "storage") == Json.mkObj [] do throw "restored storage differs"
  let called ← terminal (call (w 21) (w 7) (w 11) (w 0) (w 0) (w 35) (w 3) s)
  let reverted ← terminal (call (w 31) (w 8) (w 12) (w 0) (w 0) (w 36) (w 1) called)
  let j ← (observeState s reverted support).mapError ("call and rollback: " ++ ·)
  let ac ← j.getObjVal? "accounts"
  let resultBalance (k : String) := do
    let row ← (← ac.getObjVal? k).getObjVal? "after"
    row.getObjValAs? Nat "balance"
  unless (← resultBalance "3") == 79 && (← resultBalance "7") == 11 && (ac.getObjVal? "8").isOk == false do
    throw "call balances or rollback"
  unless (← j.getObjValAs? Nat "outsideCursor") == 2 && (← j.getObjValAs? Nat "memorySize") == 64 &&
      (← j.getObjValAs? (List Nat) "returndata") == [3] do throw "call frame"
  let memory ← j.getObjVal? "memory"
  unless (← (← memory.getObjVal? "35").getObjValAs? Nat "after") == 1 &&
      (← (← memory.getObjVal? "36").getObjValAs? Nat "after") == 3 do throw "call output coverage"
  let funded ← terminal (create (w 0) (w 0) (w 0) s)
  let created ← (observeState s funded support).mapError ("failed creation: " ++ ·)
  unless (← (← (← (← created.getObjVal? "accounts").getObjVal? "3").getObjVal? "after").getObjValAs? Nat "nonce") == 1 do
    throw "creation nonce"
  let child : TapeAnswer := {
    success := true, bytes := [0x60]
    slots := [(w 3, {storage := [(w 151, w 7)]}), (w 9, {transient := [(w 241, w 8)]})]
    accounts := [.transfer (w 3) (w 11) (w 4)]
    logs := [⟨[w 2], [3]⟩]}
  let (s, support) ← ({init with
    calls := [child], creates := [{success := true, bytes := [0x60]}]
    logs := [⟨[w 1], []⟩], otherSlots := [(w 9, {storage := [(w 91, w 2)]})]}).prepare
  let changed ← terminal (delegatecall (w 17) (w 21) (w 0) (w 0) (w 0) (w 0) s)
  let j ← (observeState s changed support).mapError ("delegatecall journal: " ++ ·)
  let delta (m : Json) (key : String) (before after : Nat) := do
    let d ← m.getObjVal? key
    unless (← d.getObjValAs? Nat "before") == before && (← d.getObjValAs? Nat "after") == after do
      throw s!"incorrect delta at {key}"
  delta (← j.getObjVal? "storage") "200" 42 0
  delta (← j.getObjVal? "storage") "151" 0 7
  let remote ← (← j.getObjVal? "otherSlots").getObjVal? "9"
  delta (← remote.getObjVal? "storage") "91" 2 0
  delta (← remote.getObjVal? "transient") "241" 0 8
  unless (← j.getObjValAs? (List Log) "logs") == [⟨[w 1], []⟩, ⟨[w 2], [3]⟩] do throw "ordered logs"
  let info ← (← (← j.getObjVal? "accounts").getObjVal? "11").getObjVal? "after"
  unless (← info.getObjValAs? Nat "balance") == 4 do throw "outside transfer"
  let dest := creationAddress s.self (s.accounts s.self).nonce none []
  let deployed ← terminal (create (w 3) (w 0) (w 0) s)
  let j ← (observeState s deployed support).mapError ("deployment: " ++ ·)
  let info ← (← (← j.getObjVal? "accounts").getObjVal? (toString dest.val)).getObjVal? "after"
  unless (← info.getObjValAs? (List UInt8) "code") == [0x60] &&
      (← info.getObjValAs? Nat "balance") == 3 do throw "deployed account"
  let unknown := {s with storage := fun k => if k == w 1729 then w 42 else s.storage k}
  unless (observeState s unknown).isOk == false do throw "unrecognized map accepted"

end Comparison
