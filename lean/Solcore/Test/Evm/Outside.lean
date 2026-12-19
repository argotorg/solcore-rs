import Solcore.Evm.Opcode

/-! Concrete child contexts, transport, world commits and local preflight failures. -/

set_option autoImplicit false

namespace Tests.EvmOutside

open Solcore.Core (Word)
open Solcore.Evm

private abbrev w := Word.ofNatModulo
private def ensure (label : String) (p : Bool) : IO Unit := unless p do throw (IO.userError label)

private def next (label : String) (result : Result) (expected : Word) : IO State := do
  match result with
  | .next (some v) t => ensure label (v == expected); return t
  | other => throw (IO.userError s!"{label}: {repr other}")

private def halted (label : String) (result : Result) (expected : Halt) : IO State := do
  match result with
  | .halt h t => ensure label (h == expected); return t
  | other => throw (IO.userError s!"{label}: {repr other}")

private def frame : State := {
  call := { address := w (2^160 + 7), caller := w 6, origin := w 4, gasprice := w 20,
            callvalue := w 90, code := [5], calldata := [3] }
  block := { number := w 8 }
  accounts := fun a => if a == w 7 then { balance := w 50 } else
    if a == w 11 then { balance := w 2, code := [11] } else {}
  storage := fun _ => w 14
  transient := fun _ => w 15
  otherSlots := fun _ => { storage := fun _ => w 16 }
  memory := fun i => UInt8.ofNat (i + 1)
  returndata := [0xaa]
  logs := [⟨[], [8]⟩] }

private def effects : Effects := {
  slots := fun _ => some ⟨fun _ => w 70, fun _ => w 71⟩
  accounts := [.setInfo (w 11) { nonce := w 3, code := [9] }, .transfer (w 11) (w 13) (w 1)]
  logs := [⟨[w 2], [0xab]⟩] }

private def callOp : CallKind → Opcode
  | .call => .call | .callcode => .callcode | .delegatecall => .delegatecall | .staticcall => .staticcall

private def invoke (kind : CallKind) (g target value i n o k : Word) (s : State) : Result :=
  let args := match kind with
    | .call | .callcode => [g,target,value,i,n,o,k]
    | .delegatecall | .staticcall => [g,target,i,n,o,k]
  (callOp kind).run args s

private def contextOK (k : CallKind) (q : CallQuestion) : Bool :=
  let c := q.child.call
  let direct := k == .call || k == .staticcall
  q.kind == k && q.gas == w 55 && q.target == w 11 &&
  c.address == (if direct then w 11 else w 7) &&
  c.caller == (if k == .delegatecall then w 6 else w 7) &&
  c.callvalue == (match k with | .delegatecall => w 90 | .staticcall => w 0 | _ => w 5) &&
  c.code == [11] && c.calldata == [4,5,6] && c.depth == 1 && c.origin == w 4 &&
  c.gasprice == w 20 && q.child.block.number == w 8 && q.child.readOnly == (k == .staticcall) &&
  (q.child.world.slots c.address).storage (w 0) == (if direct then w 16 else w 14) &&
  (q.child.world.accounts (w 7)).balance == (if k == .call then w 45 else w 50) &&
  (q.child.world.accounts (w 11)).balance == (if k == .call then w 7 else w 2) &&
  q.child.world.logs == frame.logs

private def calls : IO Unit := do
  for k in [CallKind.call, .callcode, .delegatecall, .staticcall] do
    for success in [true, false] do
      let s := { frame with outside.callAt := fun index q =>
        if index != 0 || !contextOK k q then .failure [0xff]
        else if success then .success [91,92,93] effects else .failure [94,95,96] }
      let label := s!"{repr k} success={success}"
      -- The output overlaps the input. Check both truncation and the untouched suffix.
      for outSize in [2, 40] do
        let t ← next label (invoke k (w 55) (w (2^160+11)) (w 5) (w 3) (w 3) (w 4) (w outSize) s)
          (if success then w 1 else w 0)
        let bytes : Bytes := if success then [91,92,93] else [94,95,96]
        let changed := success && k != .staticcall
        ensure (label ++ " return buffer") (t.returndata == bytes)
        let window : Bytes := if outSize == 2 then [4] ++ bytes.take 2 ++ [7,8] else [4] ++ bytes ++ [8]
        ensure (label ++ " memory") (readBytes t.memory 3 5 == window)
        ensure (label ++ " size") (t.memorySize == (if outSize == 2 then 32 else 64))
        ensure (label ++ " context") (t.call == s.call && t.block.number == s.block.number && t.outside.cursor == 1)
        ensure (label ++ " slots") (t.storage (w 0) == w (if changed then 70 else 14) &&
          t.transient (w 0) == w (if changed then 71 else 15) &&
          (t.otherSlots (w 11)).storage (w 0) == w (if changed then 70 else 16))
        ensure (label ++ " logs") (t.logs == (if changed then s.logs ++ effects.logs else s.logs))
        ensure (label ++ " sender") ((t.accounts (w 7)).balance == w (if changed && k == .call then 45 else 50))
        ensure (label ++ " recipient") ((t.accounts (w 11)).balance ==
          w (if changed then (if k == .call then 6 else 1) else 2) &&
          (t.accounts (w 11)).code == (if changed then [9] else [11]) &&
          (t.accounts (w 13)).balance == w (if changed then 1 else 0))

private def questions : IO Unit := do
  let s := { frame with outside := { gasAt := fun i => w (90-i)
                                     callAt := fun i _ => .success [UInt8.ofNat i] {} } }
  let t ← next "first gas" (Opcode.gas.run [] s) (w 90)
  let t ← next "second gas" (Opcode.gas.run [] t) (w 89)
  let ask := invoke .call (w 1) (w 9) (w 0) Word.maximum (w 0) Word.maximum (w 0)
  let t ← next "first identical call" (ask t) (w 1)
  ensure "shared gas/call cursor" (t.returndata == [2] && t.memorySize == 0)
  let t ← next "second identical call" (ask t) (w 1)
  ensure "second answer" (t.returndata == [3] && t.outside.cursor == 4)
  for k in [CallKind.call, .callcode] do
    let t ← next "underfunded" (invoke k (w 10) (w 11) (w 51) (w 96) (w 1) (w 5) (w 1) s) (w 0)
    ensure "local failure" (t.outside.cursor == 0 && t.memorySize == 128 && t.returndata == [] &&
      t.memory 5 == s.memory 5 && (t.accounts (w 7)).balance == w 50)
  let t ← next "depth" (ask { s with call.depth := 1024 }) (w 0)
  ensure "depth does not ask" (t.outside.cursor == 0 && t.returndata == [])
  for (i,n,o,k) in [(w 40,w 2,Word.maximum,w 2), (Word.maximum,w 2,w 0,w 0)] do
    let t ← halted "range overflow" (invoke .staticcall (w 0) (w 9) (w 0) i n o k s) .invalid
    ensure "range check before effects" (t.memorySize == 0 && t.outside.cursor == 0 && t.returndata == [0xaa])

private def creator := w 0xdeadbeef00000000000000000000000000000000

private def creationContextOK (q : CreateQuestion) (dst : Word) (salt : Option Word) : Bool :=
  let c := q.child.call
  let a := q.child.world.accounts
  q.salt == salt && c.address == dst && c.caller == creator && c.code == [0] &&
    c.calldata.isEmpty && c.callvalue == w 5 && c.depth == 1 && !q.child.readOnly &&
    (a dst).balance == w 8 && (a dst).nonce == w 1 && (a dst).createdThisTransaction &&
    (a creator).nonce == w 1 && (a creator).balance == w 45 && (q.child.world.slots dst).storage (w 0) == w 0

private def creations : IO Unit := do
  -- Independent CREATE and CREATE2 vectors also used in the repository's Hull tests.
  for (op, dst) in [(Opcode.create, w 0xf2048c36a5536fea3bc71d49ed59f2c65c546eea),
      (.create2, w 0xb928f69bb1d91cd65274e3c79d8986362984fda3)] do
    let salt := if op == .create2 then some (w 0) else none
    let args := [w 5, w 64, w 1] ++ salt.toList
    let s := { frame with call.address := creator, memory := fun _ => 0
                          accounts := fun a => if a == creator then { balance := w 50 }
                            else if a == dst then { balance := w 3 } else {} }
    for success in [true,false] do
      let outside : Outside := { createAt := fun i q =>
        if i != 0 || !creationContextOK q dst salt then .failure [0xff]
        else if success then .success [0x60,0] effects else .failure [0xfd] }
      let t ← next "creation result" (op.run args { s with outside }) (if success then dst else w 0)
      ensure "creation cursor/nonce/memory" (t.outside.cursor == 1 && t.memorySize == 96 &&
        t.memory 64 == 0 && (t.accounts creator).nonce == w 1 && t.call == s.call)
      ensure "creation endowment" ((t.accounts creator).balance == w (if success then 45 else 50) &&
        (t.accounts dst).balance == w (if success then 8 else 3))
      ensure "creation deposition" ((t.accounts dst).code == (if success then [0x60,0] else []) &&
        (t.accounts dst).createdThisTransaction == success && t.returndata == (if success then [] else [0xfd]))
      ensure "creation world" (t.logs == (if success then s.logs ++ effects.logs else s.logs) &&
        t.storage (w 0) == w (if success then 70 else 14) && t.transient (w 0) == w (if success then 71 else 15))
    let collision := { s with accounts := update s.accounts dst { code := [0xaa] } }
    let t ← next "collision" (op.run args collision) (w 0)
    ensure "collision checkpoint" (t.outside.cursor == 0 && (t.accounts creator).nonce == w 1 &&
      (t.accounts dst).code == [0xaa] && t.returndata == [])
    let t ← next "unfunded create" (op.run args { s with accounts := fun _ => {} }) (w 0)
    ensure "unfunded create checkpoint" (t.outside.cursor == 0 && (t.accounts creator).nonce == w 0)
    let exhausted := { s.accounts creator with nonce := w (2^64 - 1) }
    let t ← next "exhausted nonce" (op.run args { s with accounts := update s.accounts creator exhausted }) (w 0)
    ensure "nonce limit" (t.outside.cursor == 0 && (t.accounts creator).nonce == exhausted.nonce)
    for (offset, size) in [(w 0, w 49153), (Word.maximum, w 2)] do
      let t ← halted "invalid init range" (op.run ([w 0, offset, size] ++ salt.toList) s) .invalid
      ensure "invalid before checkpoint" ((t.accounts creator).nonce == w 0 && t.outside.cursor == 0 && t.memorySize == 0)
    let t ← next "bad deployed code" (op.run args { s with outside.createAt := fun _ _ => .success [0xef] effects }) (w 0)
    ensure "deposition rollback" (t.outside.cursor == 1 && (t.accounts creator).nonce == w 1 &&
      t.returndata == [] && t.logs == s.logs && (t.accounts dst).balance == w 3)

private def destruction : IO Unit := do
  for fresh in [false,true] do
    let account := { frame.accounts (w 7) with createdThisTransaction := fresh, code := [3], nonce := w 4 }
    let s := { frame with accounts := update frame.accounts (w 7) account, outside.cursor := 17 }
    for target in [7,11] do
      let t ← halted "selfdestruct" (Opcode.selfdestruct.run [w (2^160+target)] s) (.selfdestruct (w target))
      let a := t.accounts (w 7)
      ensure "destruction balance" (a.balance == w (if target == 7 && !fresh then 50 else 0) &&
        (t.accounts (w 11)).balance == w (if target == 11 then 52 else 2))
      ensure "transaction finalization deferred" (a.pendingDeletion == fresh && a.code == [3] &&
        a.nonce == w 4 && t.storage (w 0) == w 14 && t.outside.cursor == s.outside.cursor)

  let fresh := { frame.accounts (w 7) with createdThisTransaction := true }
  let nested := { frame with accounts := update frame.accounts (w 7) fresh
                             outside.callAt := fun _ _ => .success [] { accounts := [.destroy (w 7) (w 7)] } }
  let t ← next "child destruction" (invoke .delegatecall (w 10) (w 11) (w 0) (w 0) (w 0) (w 0) (w 0) nested) (w 1)
  ensure "child burn and removal mark" ((t.accounts (w 7)).balance == w 0 && (t.accounts (w 7)).pendingDeletion)

  let impossible := { frame with accounts := update frame.accounts (w 11) { balance := Word.maximum } }
  let t ← halted "destruction credit overflow" (Opcode.selfdestruct.run [w 11] impossible) .invalid
  ensure "overflow leaves balances intact" ((t.accounts (w 7)).balance == w 50 && (t.accounts (w 11)).balance == Word.maximum)

def run : IO Unit := do
  calls
  questions
  creations
  destruction

end Tests.EvmOutside
