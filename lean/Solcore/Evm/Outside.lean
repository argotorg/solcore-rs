import Solcore.Evm.Memory

/-! The backend chooses the frame's memory guard. Reads of `msize` and `gas` share
the cursor with child requests. Each request exposes the child's entry context and world. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)

def State.self (s : State) := address160 s.call.address

def State.world (s : State) : World :=
  ⟨s.accounts, update s.otherSlots s.self ⟨s.storage, s.transient⟩, s.logs⟩

/-- Transfer between canonical account keys. Check funds even for a self-call.
The credit bound matters only for ledgers with impossible total supply. -/
def Accounts.transfer? (a : Accounts) (fromAddr toAddr value : Word) : Option Accounts :=
  if value = Word.zero then some a
  else if (a fromAddr).balance < value then none
  else if fromAddr = toAddr then some a
  else if (a toAddr).balance.val + value.val < wordModulus then
    some (update (update a fromAddr { a fromAddr with balance := (a fromAddr).balance - value })
      toAddr { a toAddr with balance := (a toAddr).balance + value })
  else none

/-- Immediate SELFDESTRUCT journal entry. Account deletion itself is deferred. -/
def Accounts.destroy? (a : Accounts) (src dst : Word) : Option Accounts := do
  let account := a src
  let ledger ← a.transfer? src dst account.balance
  return if account.createdThisTransaction then
    update ledger src { ledger src with balance := Word.zero, pendingDeletion := true }
    else ledger

def AccountEffect.apply (a : Accounts) : AccountEffect → Accounts
  | .transfer src dst amount => (a.transfer? (address160 src) (address160 dst) amount).getD a
  | .destroy src dst => (a.destroy? (address160 src) (address160 dst)).getD a
  | .setInfo addr info =>
    let key := address160 addr
    let old := a key
    let created := old.createdThisTransaction ||
      (old.nonce == Word.zero && old.code.isEmpty && info.createdThisTransaction)
    update a key { old with nonce := if old.nonce ≤ info.nonce then info.nonce else old.nonce, code := info.code
                            createdThisTransaction := created
                            pendingDeletion := old.pendingDeletion || (created && info.pendingDeletion) }

/-- Only successful mutable children reach this commit. Transfers in the child
journal run on the already funded entry ledger. An invalid journal transfer is inert. -/
def Effects.commit (e : Effects) (s : State) : State :=
  let localSlots := (e.slots s.self).getD ⟨s.storage, s.transient⟩
  { s with storage := localSlots.storage, transient := localSlots.transient
           otherSlots := fun addr => (e.slots addr).getD (s.otherSlots addr)
           accounts := e.accounts.foldl AccountEffect.apply s.accounts
           logs := s.logs ++ e.logs }

def Answer.word : Answer → Word
  | .failure _ => Word.zero
  | .success .. => Word.ofNatModulo 1

def Answer.bytes : Answer → Bytes
  | .failure b | .success b _ => b

attribute [simp] Answer.word.eq_1 Answer.word.eq_2 Answer.bytes.eq_1 Answer.bytes.eq_2

/-- The backend may reserve up to 4 GiB above `size`. The frame uses the same choice at
every cursor position. -/
def memoryguard (size : Word) (s : State) : Word :=
  let g := s.outside.memoryGuard
  if size.val ≤ g.val ∧ g.val ≤ size.val + 2 ^ 32 then g else size

def msize (s : State) : Result :=
  .next (some (s.outside.msizeAt s.outside.cursor)) { s with outside := s.outside.advance }

def gas (s : State) : Result :=
  .next (some (s.outside.gasAt s.outside.cursor)) { s with outside := s.outside.advance }

/-- The four CALL-family signatures share transport, but have different child contexts. -/
structure CallArgs where
  kind : CallKind
  gas : Word
  target : Word
  value : Word
  inOffset : Word
  inSize : Word
  outOffset : Word
  outSize : Word

namespace CallArgs

def extent (m : CallArgs) : Nat :=
  max (rangeEnd m.inOffset.val m.inSize.val) (rangeEnd m.outOffset.val m.outSize.val)

def entryAccounts (m : CallArgs) (s : State) : Option Accounts :=
  match m.kind with
  | .call => s.accounts.transfer? s.self (address160 m.target) m.value
  | .callcode => if (s.accounts s.self).balance < m.value then none else some s.accounts
  | .delegatecall | .staticcall => some s.accounts

def admitted (m : CallArgs) (s : State) : Bool :=
  s.call.depth < 1024 && (m.entryAccounts s).isSome

def question (m : CallArgs) (s : State) : CallQuestion :=
  let target := address160 m.target
  let childCall := { s.call with
    address := if m.kind == .call || m.kind == .staticcall then target else s.self
    caller := if m.kind == .delegatecall then address160 s.call.caller else s.self
    callvalue := match m.kind with
      | .delegatecall => s.call.callvalue | .staticcall => Word.zero | _ => m.value
    calldata := readBytes s.memory m.inOffset.val m.inSize.val
    code := (s.accounts target).code
    depth := s.call.depth + 1 }
  ⟨m.kind, m.gas, target,
    ⟨{ s.world with accounts := (m.entryAccounts s).getD s.accounts }, childCall, s.block,
      m.kind == .staticcall⟩⟩

def reply (m : CallArgs) (s : State) : Answer :=
  if m.admitted s then s.outside.callAt s.outside.cursor (m.question s) else .failure []

def commit (m : CallArgs) (s : State) : Answer → State
  | .failure _ => s
  | .success _ e =>
    if m.kind = .staticcall then s
    else e.commit { s with accounts := (m.entryAccounts s).getD s.accounts }

/-- Read all input before copying output. -/
def applyReply (m : CallArgs) (s : State) (a : Answer) : State :=
  { m.commit s a with
    memory := writeBytes s.memory m.outOffset.val (a.bytes.take m.outSize.val)
    memorySize := expandedSize s.memorySize m.extent
    returndata := a.bytes
    outside := if m.admitted s then s.outside.advance else s.outside }

/-- Parent after a call with addressable ranges. -/
def after (m : CallArgs) (s : State) : State := m.applyReply s (m.reply s)

def run (m : CallArgs) (s : State) : Result :=
  if m.extent ≤ wordModulus then
    let a := m.reply s
    .next (some a.word) (m.applyReply s a)
  else .halt .invalid s

end CallArgs

def call (g target v i n o k : Word) := (CallArgs.mk .call g target v i n o k).run
def callcode (g target v i n o k : Word) := (CallArgs.mk .callcode g target v i n o k).run
def delegatecall (g target i n o k : Word) := (CallArgs.mk .delegatecall g target Word.zero i n o k).run
def staticcall (g target i n o k : Word) := (CallArgs.mk .staticcall g target Word.zero i n o k).run

/-- CREATE uses RLP([20-byte creator, minimal unsigned nonce]). Both items and
the list have short RLP prefixes even at the largest admitted creator nonce. -/
def creationAddress (creator nonce : Word) (salt : Option Word) (init : Bytes) : Word :=
  let sender := (wordBytes creator).drop 12
  let preimage := match salt with
    | some k => 0xff :: (sender ++ wordBytes k ++ wordBytes (hashBytes init))
    | none =>
      let be := (wordBytes nonce).dropWhile (· == 0)
      let encoded := if be.length = 1 && nonce.val < 128 then be else UInt8.ofNat (128 + be.length) :: be
      let payload := (0x94 : UInt8) :: (sender ++ encoded)
      UInt8.ofNat (192 + payload.length) :: payload
  address160 (hashBytes preimage)

structure CreateArgs where
  value : Word
  offset : Word
  size : Word
  salt : Option Word

namespace CreateArgs

def input (m : CreateArgs) (s : State) := readBytes s.memory m.offset.val m.size.val

def target (m : CreateArgs) (s : State) :=
  creationAddress s.self (s.accounts s.self).nonce m.salt (m.input s)

/-- The creator nonce is checkpointed before collision checking or executing init code. -/
def bump (s : State) : State :=
  let creator := s.accounts s.self
  { s with accounts := update s.accounts s.self { creator with nonce := creator.nonce + Word.ofNatModulo 1 } }

def question (m : CreateArgs) (s : State) (dst : Word) (funded : Accounts) : CreateQuestion :=
  let newborn := { funded dst with nonce := Word.ofNatModulo 1, code := [], createdThisTransaction := true,
                                   pendingDeletion := false }
  let world := { s.world with accounts := update funded dst newborn, slots := update s.world.slots dst {} }
  let child := { s.call with address := dst, caller := s.self, callvalue := m.value,
                             calldata := [], code := m.input s, depth := s.call.depth + 1 }
  ⟨m.salt, ⟨world, child, s.block, false⟩⟩

def deployed (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects) : State :=
  let dst := q.child.call.address
  let t := e.commit { s with accounts := q.child.world.accounts, otherSlots := update s.otherSlots dst {} }
  { t with returndata := [], outside := s.outside.advance
           accounts := update t.accounts dst { t.accounts dst with code } }

def validCode (code : Bytes) : Bool := code.length ≤ 24576 && code.head? != some 0xef

/-- The outside supplies init's result. Code deposition and the EIP-211 parent
return buffer are handled here. Reverted init data is visible to the parent. -/
def complete (s : State) (q : CreateQuestion) : Answer → Result
  | .failure data => .next (some Word.zero) { s with returndata := data, outside := s.outside.advance }
  | .success code e =>
    if validCode code then .next (some q.child.call.address) (deployed s q code e)
    else .next (some Word.zero) { s with returndata := [], outside := s.outside.advance }

def blocked (m : CreateArgs) (s : State) : Bool :=
  let creator := s.accounts s.self
  s.call.depth ≥ 1024 || creator.balance < m.value || creator.nonce.val ≥ 2^64 - 1

def request? (m : CreateArgs) (s checkpoint : State) : Option CreateQuestion :=
  let dst := m.target s
  let existing := checkpoint.accounts dst
  if existing.nonce != Word.zero || !existing.code.isEmpty then none
  else (checkpoint.accounts.transfer? s.self dst m.value).map (m.question checkpoint dst)

/-- The checkpoint and optional init-frame question. Failure before admission
preserves the nonce. Failure after admission keeps the increment. -/
def entry (m : CreateArgs) (s : State) : State × Option CreateQuestion :=
  if m.blocked s then (s, none) else (bump s, m.request? s (bump s))

def attempt (m : CreateArgs) (s : State) : Result :=
  let (checkpoint, request) := m.entry s
  match request with
  | none => .next (some Word.zero) { checkpoint with returndata := [] }
  | some q => complete checkpoint q (s.outside.createAt s.outside.cursor q)

def run (m : CreateArgs) (s : State) : Result :=
  if m.size.val > 49152 then .halt .invalid s
  else withMemory m.offset.val m.size.val s m.attempt

end CreateArgs

def create (v i n : Word) := (CreateArgs.mk v i n none).run
def create2 (v i n salt : Word) := (CreateArgs.mk v i n (some salt)).run

def selfdestruct (beneficiary : Word) (s : State) : Result :=
  let dst := address160 beneficiary
  match s.accounts.destroy? s.self dst with
  | none => .halt .invalid s
  | some accounts => .halt (.selfdestruct dst) { s with accounts }

end Solcore.Evm
