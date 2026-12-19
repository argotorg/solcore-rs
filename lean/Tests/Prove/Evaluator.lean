import Solcore.Prove.Load.PreludeDocument
import Solcore.Prove.Load.Labels
import Solcore.Prove.Load.Lookup
import Solcore.Prove.Tactic.Outcome

/-! Execute the ordinary reader's values and the evaluator at the runtime named by metadata.
One input line describes one independent call. Storage is returned as a finite map. -/

open Lean Solcore Solcore.Prove SourceSemantics Dynamic Eval

namespace RuntimeProbe

structure HostEvent where
  kind : String
  gas : Nat := 0
  target : Nat := 0
  value : Nat := 0
  input : String := "0x"
  output : String := "0x"
  success : Bool := false
  deriving ToJson, FromJson

structure CallInput where
  calldata : String
  value : Nat := 0
  caller : Nat := 0
  address : Nat := 0
  code : String := "0x"
  balance : Nat := 0
  gasprice : Nat := 0
  timestamp : Nat := 0
  number : Nat := 0
  gaslimit : Nat := 0
  basefee : Nat := 0
  prevrandao : Nat := 0
  coinbase : Nat := 0
  chainid : Nat := 0
  storage : List (Nat × Nat) := []
  slots : List Nat := []
  host : List HostEvent := []
  deriving FromJson, ToJson

private def readD (action : Load.D α) : Except String α :=
  action.mapError fun | .bad s | .form s => s

private def readFile (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def own (lib : Load.Library) : Program :=
  ⟨lib.ownSignatures, lib.definitions.toList.map Prod.snd, lib.methods.toList.map Prod.snd⟩

private def whole (lib : Load.Library) : Except String Unit := do
  unless lib.leftOut.isEmpty do
    throw <| "; ".intercalate (lib.leftOut.toList.map fun i => s!"{i.name}: {i.reason}")

private def byteString (s : String) : Except String Evm.Bytes := do
  let '0' :: 'x' :: cs := s.toList | throw "bytes need a 0x prefix"
  let digits := "0123456789abcdef".toList
  let mut bs := #[]
  let mut hi : Option Nat := none
  for c in cs do
    let n := digits.idxOf c.toLower
    unless n < 16 do throw "invalid hex digit"
    if let some h := hi then
      bs := bs.push (16 * h + n).toUInt8
      hi := none
    else hi := some n
  if hi.isSome then throw "incomplete hex byte"
  return bs.toList

private def hex (data : Evm.Bytes) : String :=
  let digits := "0123456789abcdef".toList
  "0x" ++ String.ofList (data.flatMap fun b => [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

private def load (std main : Json) : Except String (Load.Library × Program) := do
  let pre ← readD Load.readPrelude
  let std ← readD (Load.readLibraryWithLabels (own pre) (some pre) std)
  whole std
  let depends ← main.getObjValAs? (List Json) "depends"
  let base := if depends.isEmpty then pre else std
  let baseProgram := if depends.isEmpty then own pre else (own pre).extend (own std)
  let lib ← readD (Load.readLibraryWithLabels baseProgram (some base) main)
  return (lib, baseProgram.extend (own lib))

private def runtime (lib : Load.Library) (p : Program) (contract : String) : Except String (EvalM Value) := do
  let some info := lib.contracts.find? (·.name == contract) | throw s!"unknown contract {contract}"
  -- The SAIL writer names a contract's `runtime` only when it generates the dispatching main.
  -- A contract that declares its own `main` gets no generated dispatch, and that `main` runs.
  let entry := info.runtime.orElse fun _ =>
    if info.methods.isEmpty then info.sourceFunction? "main" else none
  let some runtime := entry | throw s!"{contract} has no runtime entry"
  let some (name,sig) := lib.functions.find? (·.2.id == runtime) | throw "runtime signature missing"
  -- A type parameter that the entry's type leaves open is one its compiled body does not need at
  -- a concrete type: solcore-rs refuses a body that does (SC0401). Any type serves; `()` is taken.
  let found := (Load.matchType sig.scheme.body sig.scheme.body []).getD []
  let stated := sig.scheme.parameters.map fun p => (found.lookup? p).getD TypeSystem.Ty.unit
  let inst ← readD (Load.instantiateFunction sig sig.scheme.body (some stated))
  let some body := functionInstance? p inst | do
    let reason := (lib.leftOut.find? (·.name == name)).map (·.reason) |>.getD "runtime body missing"
    throw s!"{name}: {reason}"
  return invokeBody p body [] []

/-- Replay only matching immediate child calls. A mismatched request is a harness diagnostic.
Child return data comes from the node, independently of the parent's eventual outcome. -/
private def outside (events : List HostEvent) : Except String Evm.Outside := do
  let tape ← events.toArray.mapM fun e => do pure (e, ← byteString e.input, ← byteString e.output)
  return {
    gasAt := fun i => match tape[i]? with
      | some (e,_,_) => if e.kind == "gas" then .ofNatModulo e.gas else
          dbgTrace s!"unexpected GAS request at host event {i}" fun _ => .zero
      | none => dbgTrace s!"unrecorded GAS request at host event {i}" fun _ => .zero
    callAt := fun i q => Id.run do
      let kind := match q.kind with
        | .call => "call" | .staticcall => "staticcall" | .delegatecall => "delegatecall" | .callcode => "callcode"
      if let some (e, args, result) := tape[i]? then
        if e.kind == kind && e.target == q.target.val && e.value == q.child.call.callvalue.val &&
            args == q.child.call.calldata then
          return if e.success then .success result {} else .failure result
      return dbgTrace s!"unexpected {kind} to {q.target.val} with value {q.child.call.callvalue.val} and {hex q.child.call.calldata} at host event {i}"
        fun _ => .failure []
    createAt := fun i _ => dbgTrace s!"unrecorded CREATE at host event {i}" fun _ => .failure [] }

/-- Native observation only. Refuse an unrecognized representation instead of silently
sampling slots. The witness identifies both the update closure and its captures. -/
@[extern "solcore_probe_storage_keys"]
private def storageKeys (_initial _final _witness : @& (Core.Word → Core.Word))
    (_key _value : @& Core.Word) : Option (Array Core.Word) := none

private def runCall (action : EvalM Value) (input : CallInput) : Except String Json := do
  let word := Core.Word.ofNatModulo
  let fields := [input.value,input.caller,input.address,input.balance,input.gasprice,input.timestamp,input.number,
    input.gaslimit,input.basefee,input.prevrandao,input.coinbase,input.chainid] ++
    input.slots ++ input.storage.flatMap fun (k,v) => [k,v]
  unless fields.all (· < Core.wordModulus) do throw "quantity exceeds 256 bits"
  let code ← byteString input.code
  let call : Evm.Call := {
    caller := word input.caller, origin := word input.caller, address := word input.address
    callvalue := word input.value, calldata := ← byteString input.calldata, code, gasprice := word input.gasprice }
  let block : Evm.Block := {
    timestamp := word input.timestamp, number := word input.number, gaslimit := word input.gaslimit
    basefee := word input.basefee, coinbase := word input.coinbase, prevrandao := word input.prevrandao
    chainid := word input.chainid }
  let credited := if input.caller == input.address then input.balance else input.balance + input.value
  unless credited < Core.wordModulus do throw "entry account balance overflows"
  let initial : Evm.State := {
    call, block, outside := ← outside input.host, storage := fun k => word ((input.storage.lookup k.val).getD 0)
    accounts := fun a => if a == call.address then {balance := word credited, code} else {} }
  let some (result,h) := action.outcome ⟨[], initial⟩ | return Json.mkObj [("unavailable", "no evaluator outcome")]
  let (status, data, commit) ← match result with
    | .error (.refused why) => return Json.mkObj [("unavailable", toJson (reprStr why))]
    | .error (.fault why) =>
      if let some data := revertData? why then pure ("revert",data,false) else
      match why with
      | .halted (.output bs) => pure ("output",bs,true)
      | .halted .stop => pure ("stop",[],true)
      | .halted .invalid => pure ("invalid",[],false)
      | _ => pure ("fault:" ++ reprStr why, [], false)
    -- Every call here runs a contract's runtime entry: when its body returns, the entry ends
    -- with `stop` and the state after it, and the returned value is dropped.
    | .ok _ => pure ("stop", [], true)
  if h.evm.outside.cursor > input.host.length then
    return Json.mkObj [("unavailable", "external operation needs a recorded host event")]
  let final := if commit then h.evm else initial
  let key := word 17
  let value := word 23
  let witness := Evm.sstore key value initial
  let some writes := storageKeys initial.storage final.storage witness.storage key value
    | throw "cannot enumerate native storage updates; use the matching sail-runtime executable"
  let keys := (input.slots ++ input.storage.map Prod.fst ++ writes.toList.map (·.val)).eraseDups.mergeSort
  let slots := keys.filter fun k => input.slots.contains k || final.storage (word k) != .zero
  return Json.mkObj [("status", toJson status), ("data", toJson (hex data)),
    ("balance", toJson (if commit then (final.accounts call.address).balance.val else input.balance)),
    ("hostUsed", toJson h.evm.outside.cursor), ("storage", toJson (slots.map fun k => (k, (final.storage (word k)).val))),
    ("logs", toJson (final.logs.map fun log => Json.mkObj [
      ("topics", toJson (log.topics.map (·.val))), ("data", toJson (hex log.data))]))]

def serve (std main contract : String) : IO Unit := do
  let std ← readFile std
  let main ← readFile main
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let loaded := load std main
  let prepared := loaded.bind fun (lib,p) => runtime lib p contract
  let ledger := match loaded with
    | .error reason => Json.mkObj [("readerError", toJson reason)]
    | .ok (lib,_) => Json.mkObj [("leftOut", toJson (lib.leftOut.map fun item =>
        Json.mkObj [("name",toJson item.name),("reason",toJson item.reason)]))]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept do
      let data ← Json.parse line
      if (data.getObjValAs? Bool "inspect").toOption == some true then return ledger
      let _ ← data.getObjVal? "calldata"
      let host ← ((data.getObjVal? "host").toOption.getD (Json.arr #[])).getArr?
      let defaults := toJson ({kind := ""} : HostEvent)
      let data := data.setObjVal! "host" (.arr (host.map (defaults.mergeObj ·)))
      let input ← fromJson? ((toJson ({calldata := ""} : CallInput)).mergeObj data)
      match prepared with
      | .error reason => return Json.mkObj [("unavailable", toJson ("loader: " ++ reason))]
      | .ok action => runCall action input
    stdout.putStrLn result.compress
    stdout.flush

end RuntimeProbe

def main (args : List String) : IO UInt32 := do
  let [std, main, contract] := args | do
    IO.eprintln "usage: sail-runtime STD.sail.json MAIN.sail.json QUALIFIED-CONTRACT < calls.jsonl"
    return 2
  RuntimeProbe.serve std main contract
  return 0
