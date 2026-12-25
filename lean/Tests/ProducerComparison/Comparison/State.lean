import Comparison.Structure
import Solcore.Prove.Comparison.Footprint

open Lean Solcore Solcore.Core Solcore.Evm
namespace Comparison

instance : FromJson Word where
  fromJson? j := do
    let n ← j.getNat?
    unless n < wordModulus do throw "word exceeds 256 bits"
    return .ofNatModulo n

instance : FromJson UInt8 where
  fromJson? j := do
    let n ← j.getNat?
    unless n < 256 do throw "byte exceeds 255"
    return n.toUInt8

deriving instance ToJson, FromJson for AccountInfo, Account, Log, Call
deriving instance FromJson for AccountEffect

structure SlotInput where
  storage : List (Word × Word) := []
  transient : List (Word × Word) := []
  deriving FromJson

structure TapeAnswer where
  success : Bool := false
  bytes : Bytes := []
  slots : List (Word × SlotInput) := []
  accounts : List AccountEffect := []
  logs : List Log := []
  deriving FromJson

structure StateInput extends SlotInput where
  memory : List (Nat × Byte) := []
  memorySize : Nat := 0
  accounts : List (Word × Account) := []
  otherSlots : List (Word × SlotInput) := []
  logs : List Log := []
  returndata : Bytes := []
  call : Call := {}
  /-- In the order of the scalar fields of Evm.Block. -/
  blockWords : List Word := List.replicate 8 Word.zero
  blockhash : List (Word × Word) := []
  blobhash : List (Word × Word) := []
  cursor : Nat := 0
  gas : List Word := []
  calls : List TapeAnswer := []
  creates : List TapeAnswer := []
  deriving FromJson

def sparse [BEq K] (entries : List (K × V)) (otherwise : V) (key : K) : V :=
  (entries.lookup key).getD otherwise

/-- A materialized finite function with its complete support. The reader builds it once
so the outside answer and the observer can refer to the identical function. -/
structure WordRoot where
  read : Word → Word
  keys : List Word
  covers : Prove.Comparison.Supported keys (fun _ => Word.zero) read

private def wordRoot (entries : List (Word × Word)) : WordRoot :=
  ⟨sparse entries Word.zero, entries.map Prod.fst, by
    intro k hk
    induction entries with
    | nil => rfl
    | cons kv xs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      simpa [sparse, List.lookup, beq_eq_false_iff_ne.mpr hk.1] using ih hk.2⟩

structure HostSupport where
  roots : List WordRoot := []
  overlays : List (Effects × List Word) := []

private def prepareSlots (i : SlotInput) : Slots × List WordRoot :=
  let s := wordRoot i.storage
  let t := wordRoot i.transient
  (⟨s.read,t.read⟩,[s,t])

private def prepareAnswer (a : TapeAnswer) : Answer × HostSupport := Id.run do
  if !a.success then return (.failure a.bytes,{})
  let rows := a.slots.map fun (k, v) => (k, prepareSlots v)
  let assigned := rows.map fun (k, v, _) => (k, v)
  let effects : Effects := ⟨fun k => assigned.lookup k, a.accounts, a.logs⟩
  return (.success a.bytes effects, ⟨rows.flatMap fun r => r.2.2, [(effects, assigned.map Prod.fst)]⟩)

def StateInput.prepare (i : StateInput) : Except String (State × HostSupport) := do
  let [coinbase, timestamp, number, prevrandao, gaslimit, chainid, basefee, blobbasefee] :=
    i.blockWords | throw "blockWords must contain the eight scalar fields of Evm.Block"
  let calls := i.calls.map prepareAnswer
  let creates := i.creates.map prepareAnswer
  let localMaps := prepareSlots i.toSlotInput
  let others := i.otherSlots.map fun (k,v) => (k, prepareSlots v)
  let support := calls.map Prod.snd ++ creates.map Prod.snd
  let zeroMaps : Slots := {}
  let zeros : List WordRoot := [⟨zeroMaps.storage, [], fun _ _ => rfl⟩, ⟨zeroMaps.transient, [], fun _ _ => rfl⟩]
  let state : State := {
    storage := localMaps.1.storage, transient := localMaps.1.transient
    memory := sparse i.memory 0, memorySize := i.memorySize, returndata := i.returndata
    accounts := sparse i.accounts {}, call := i.call, logs := i.logs
    block := ⟨coinbase, timestamp, number, prevrandao, gaslimit, chainid, basefee, blobbasefee,
      sparse i.blockhash Word.zero, sparse i.blobhash Word.zero⟩
    otherSlots := sparse (others.map fun (a, v, _) => (a, v)) zeroMaps
    outside := { cursor := i.cursor, gasAt := fun n => (i.gas[n]?).getD Word.zero
                 callAt := fun n _ => (calls[n]?.map Prod.fst).getD (.failure [])
                 createAt := fun n _ => (creates[n]?.map Prod.fst).getD (.failure []) } }
  return (state, ⟨zeros ++ localMaps.2 ++ (others.flatMap fun r => r.2.2) ++ support.flatMap (·.roots),
    support.flatMap (·.overlays)⟩)

-- Runtime observations only. Neither function is used to prove equality in Lean.
@[extern "comparison_same"] private def sameObject (_a _b : @& α) : Bool := false

private structure MapShape (K V : Type) where
  witness : K → V
  key : K
  /-- Point (1), word (32), byte list (2), optional map selection (3), or finite overlay (0). -/
  width : Nat := 1
  bytes : Bytes := []
  baseline : Option (K → V) := none
  frame : Option State := none
  innerKey : Option K := none
  extra : List K := []

@[extern "comparison_ranges"] private def changedRanges (base final : @& (K → V))
    (_shapes : @& Array (MapShape K V)) : Option (Array (K × Nat)) :=
  if sameObject base final then some #[] else none

@[extern "comparison_frame_parent"] private def frameParent {K V : Type} (_base : @& (K → V)) (_frame : @& State)
    (_wrapper _current : @& (K → V)) : Option (K → V) := none

@[extern "comparison_map_parent"] private def mapParent {K V : Type}
    (_example _child : @& (K → V)) : Option (K → V) := none

private def changes [BEq V] [ToJson V] (keys : List K) (name : K → String)
    (before after : K → V) : Json :=
  Json.mkObj (keys.filterMap fun k =>
    if before k == after k then none else
      some (name k, json% {before:$(toJson (before k)), after:$(toJson (after k))}))

private def ranges (label : String) (before after : K → V) (shapes : Array (MapShape K V)) : Except String (List (K × Nat)) :=
  match changedRanges before after shapes with
  | some rs => .ok rs.toList
  | none => .error s!"cannot certify {label} write footprint in this build"

private def nextState (r : Result) (s : State) : State :=
  match r with | .next _ t | .halt _ t => t | .refused .. => s

@[noinline] private def atAccount (accounts : Accounts) (a : Word) (v : Account) : Accounts :=
  update accounts a v

@[noinline] private def atAddress (other : Word → Slots) (a : Word) (slots : Slots) :=
  update other a slots

/-- Subtract the common initial map. A repeated write or a write back to the initial value
does not distinguish executions. Unknown representations prevent an agreement verdict. -/
def observeState (s t : State) (host : HostSupport := {}) : Except String Json := do
  let k := Word.ofNatModulo 17
  let v := Word.ofNatModulo 23
  let sample := [17, 23, 42].map UInt8.ofNat
  let q := (CreateArgs.mk Word.zero Word.zero Word.zero none).question s k s.accounts
  let dep := CreateArgs.deployed s q [] {}
  let clear := dep.otherSlots k
  have cleared : clear = ({} : Slots) := by
    change update s.otherSlots k ({} : Slots) k = _
    simp [update]
  let roots : List WordRoot :=
    ⟨clear.storage, [], fun _ _ => by rw [cleared]⟩ ::
    ⟨clear.transient, [], fun _ _ => by rw [cleared]⟩ :: host.roots
  let wordShapes (f : Word → Word) : Array (MapShape Word Word) :=
    let init := {s with storage := f, transient := f}
    #[{witness := (sstore k v init).storage, key := k}, {witness := (tstore k v init).transient, key := k}]
  let wordChanges (label : String) (a b : Word → Word) := do
    if let some writes := changedRanges a b (wordShapes a) then
      return changes (writes.toList.map Prod.fst) (toString ·.val) a b
    -- A successful child can replace the entire slot map. Both finite roots must be known.
    if let some initial := roots.find? (sameObject a ·.read) then
      for root in roots do
        if let some writes := changedRanges root.read b (wordShapes root.read) then
          return changes (initial.keys ++ root.keys ++ writes.toList.map Prod.fst) (toString ·.val) a b
    throw s!"cannot certify {label} write footprint in this build"
  let storage ← wordChanges "storage" s.storage t.storage
  let transient ← wordChanges "transient" s.transient t.transient
  let memory ← ranges "memory" s.memory t.memory #[
    {witness := (nextState (mstore8 k v s) s).memory, key := k.val},
    {witness := (nextState (mstore k v s) s).memory, key := k.val, width := 32},
    {witness := writeBytes s.memory k.val sample, key := k.val, width := 2, bytes := sample}]
  let bytes := changes (memory.flatMap fun (start, n) => List.range' start n) toString s.memory t.memory
  let bumped := CreateArgs.bump {s with call := {s.call with address := k}}
  let funded := atAccount (atAccount s.accounts v {}) k { balance := v }
  let some transfer := Accounts.transfer? funded k v (Word.ofNatModulo 1)
    | throw "could not construct transfer witness"
  let newborn := atAccount s.accounts k { createdThisTransaction := true }
  let some destroy := Accounts.destroy? newborn k k | throw "could not construct deletion witness"
  let effects := (({} : Effects), []) :: host.overlays
  let effectShapes : Array (MapShape Word Account) := effects.toArray.map fun (e, _) =>
    let keys := e.accounts.flatMap fun event => match event with
      | .transfer a b _ | .destroy a b => [address160 a, address160 b]
      | .setInfo a _ => [address160 a]
    {witness := (e.commit s).accounts, key := k, width := 0, extra := keys}
  let callArgs : CallArgs := ⟨.delegatecall, k, v, Word.zero, k, v, k, v⟩
  let selection := (callArgs.question s).child.world.accounts
  let mut accountShapes := effectShapes ++ #[
    {witness := selection, key := k, width := 3},
    {witness := atAccount s.accounts k {}, key := k}, {witness := bumped.accounts, key := k},
    {witness := transfer, key := v, baseline := some funded, innerKey := some k},
    {witness := destroy, key := k, baseline := some newborn},
    {witness := q.child.world.accounts, key := k}]
  if let some parent := mapParent (({} : Effects).commit s).accounts dep.accounts then
    accountShapes := accountShapes.push {witness := dep.accounts, key := k, baseline := some parent}
  let accounts ← ranges "accounts" s.accounts t.accounts accountShapes
  let accountDelta := changes (accounts.map Prod.fst) (toString ·.val) s.accounts t.accounts
  let overlays : Array (MapShape Word Slots) := effects.toArray.map fun (e, keys) =>
    {witness := (e.commit s).otherSlots, key := k, width := 0, frame := some s, extra := keys}
  let emptyOverlay := (({} : Effects).commit s).otherSlots
  let mut shapes := overlays.push {witness := atAddress s.otherSlots k {}, key := k}
  if let some reset := frameParent s.otherSlots s emptyOverlay dep.otherSlots then
    shapes := shapes.push {witness := reset, key := k}
  let addresses ← ranges "otherSlots" s.otherSlots t.otherSlots shapes
  let mut other := []
  for a in (addresses.map Prod.fst).eraseDups do
    let l := s.otherSlots a
    let r := t.otherSlots a
    let st ← wordChanges "other storage" l.storage r.storage
    let tr ← wordChanges "other transient" l.transient r.transient
    if st != Json.mkObj [] || tr != Json.mkObj [] then
      other := (toString a.val, json% {storage:$(st), transient:$(tr)}) :: other
  let b := t.block
  unless sameObject b.blockhash s.block.blockhash && sameObject b.blobhash s.block.blobhash do
    throw "cannot certify block hash functions"
  unless t.outside.memoryGuard == s.outside.memoryGuard do throw "memory guard differs"
  unless sameObject t.outside.gasAt s.outside.gasAt && sameObject t.outside.msizeAt s.outside.msizeAt &&
      sameObject t.outside.callAt s.outside.callAt &&
      sameObject t.outside.createAt s.outside.createAt do throw "cannot certify outside answer functions"
  return json% {storage:$(storage), transient:$(transient), memory:$(bytes), memorySize:$(t.memorySize),
    accounts:$(accountDelta), otherSlots:$(Json.mkObj other), logs:$(t.logs), returndata:$(t.returndata),
    call:$(t.call), blockWords:$([b.coinbase,b.timestamp,b.number,b.prevrandao,b.gaslimit,b.chainid,b.basefee,b.blobbasefee]),
    outsideCursor:$(t.outside.cursor)}

/-- Deliberate post-run perturbations for controls of the observer. -/
def plant (field : String) (key value : Word) (s : State) : Except String State :=
  match field with
  | "storage" => pure (sstore key value s)
  | "transient" => pure (tstore key value s)
  | "memory" => pure (nextState (mstore8 key value s) s)
  | "accounts" => pure {s with accounts := atAccount s.accounts key {s.accounts key with balance := value}}
  | "otherSlots" =>
    let localSlots := s.otherSlots key
    let slot := (sstore key value {s with storage := localSlots.storage}).storage
    pure {s with otherSlots := atAddress s.otherSlots key {localSlots with storage := slot}}
  | "logs" => pure {s with logs := s.logs ++ [⟨[key,value],[]⟩]}
  | _ => throw s!"unknown observer control {field}"

end Comparison
