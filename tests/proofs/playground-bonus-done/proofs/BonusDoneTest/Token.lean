import StdProofs
import Sol.Main

/-! workshop-bonus-done's token, the modules `Token`, `hooks`, `change`, `events` and `ownable` of
`Sol.Main`, proved with std's laws and the laws `solcore_storage_derived` gives for the stored
`Ownable` and hook. Every method but the getters calls `apply`, which loads the stored hook
`Stacked<Stacked<MaxTransfer, Blocked>, NoBurn>` by its derived `CanStore.load`, with `AddressClean`
of `Blocked`'s word as the premise, and runs its `check` before the balance arms. The limit and the
blocked address are the stored words, not the constructor's. `MaxTransfer`'s and `Blocked`'s
`require`s write their messages on the success path too, so a transfer that passes the hooks has
"transfer above limit" and "recipient blocked" allocated, and "insufficient balance" after them.
Each law and method theorem is one `solcore_run` with definitions and facts, and `FreeMemory s n`
is the only memory premise, `n` the bytes the path's messages take. -/

namespace Solcore.Prove.BonusDoneTest.Token
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation nominalWord implEvidence evidenceDictionary)
open Evm.StringMemory (slots)
open Sol.Main.hooks

-- One line per stored data type, the inner ones first.
solcore_storage_derived Sol.Main.ownable.Ownable as Own
solcore_storage_derived MaxTransfer as MT
solcore_storage_derived Blocked as Bl
solcore_storage_derived NoBurn as NB
solcore_storage_derived Stacked<MaxTransfer, Blocked> as Inner
solcore_storage_derived Stacked<Stacked<MaxTransfer, Blocked>, NoBurn> as Hook

solcore_field Sol.Main.Token.Token.contract["ownable"] as OwnableField, ownableSlot
solcore_field Sol.Main.Token.Token.contract["hook"] as HookField, hookSlot
solcore_field Sol.Main.Token.Token.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.Token.Token.contract["supply"] as Supply, supplySlot

-- The hooks' types and their `TransferHook` evidence, for the two `Stacked` instances' `check`.
local notation "MTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.hooks.MaxTransfer.id)
local notation "BTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.hooks.Blocked.id)
local notation "NTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.hooks.NoBurn.id)
local notation "InnerTy" => TypeSystem.Ty.application (TypeSystem.Ty.application
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.hooks.Stacked.id)) MTy) BTy
local notation "maxHook" => implEvidence Sol.Main.hooks.«impl#TransferHook<MaxTransfer>».signature [] []
local notation "blockedHook" => implEvidence Sol.Main.hooks.«impl#TransferHook<Blocked>».signature [] []
local notation "noBurnHook" => implEvidence Sol.Main.hooks.«impl#TransferHook<NoBurn>».signature [] []
local notation "innerHook" =>
  implEvidence Sol.Main.hooks.«impl#TransferHook<Stacked($0,$1)>».signature [MTy, BTy] [maxHook, blockedHook]

solcore_prepare Sol.Main.hooks.«impl#TransferHook<MaxTransfer>».check.definition as CheckMax
solcore_prepare Sol.Main.hooks.«impl#TransferHook<Blocked>».check.definition as CheckBlocked
solcore_prepare Sol.Main.hooks.«impl#TransferHook<NoBurn>».check.definition as CheckNoBurn
solcore_prepare Sol.Main.hooks.«impl#TransferHook<Stacked($0,$1)>».check.definition as CheckInner
  at [MTy, BTy] with evidenceDictionary [maxHook, blockedHook]
solcore_prepare Sol.Main.hooks.«impl#TransferHook<Stacked($0,$1)>».check.definition as CheckOuter
  at [InnerTy, NTy] with evidenceDictionary [innerHook, noBurnHook]
solcore_prepare Sol.Main.Token.topic.definition as Topic
solcore_prepare Sol.Main.events.emitTransfer.definition as EmitTransfer
solcore_prepare Sol.Main.Token.logTransfer.definition as LogTransfer
solcore_prepare Sol.Main.ownable.requireOwner.definition as RequireOwner
solcore_prepare Sol.Main.ownable.transferred.definition as Transferred
solcore_prepare Sol.Main.ownable.ownerOf.definition as OwnerOf
solcore_prepare Sol.Main.Token.Token.contract["apply"] as Apply
solcore_prepare Sol.Main.Token.Token.contract["transfer"] as Transfer
solcore_prepare Sol.Main.Token.Token.contract["burn"] as Burn
solcore_prepare Sol.Main.Token.Token.contract["mint"] as Mint
solcore_prepare Sol.Main.Token.Token.contract["transferOwnership"] as TransferOwnership
solcore_prepare Sol.Main.Token.Token.contract["balanceOf"] as BalanceOf
solcore_prepare Sol.Main.Token.Token.contract["totalSupply"] as TotalSupply
solcore_prepare Sol.Main.Token.Token.contract["owner"] as OwnerM

/-- The owner word the `ownable` field holds. -/
def ownerOf (s : Evm.State) := s.storage ownableSlot
/-- The stored hook's limit, `MaxTransfer`'s word at the hook's first slot. -/
def limitOf (s : Evm.State) := s.storage hookSlot
/-- The stored hook's blocked address, `Blocked`'s word at the hook's second slot. -/
def blockedOf (s : Evm.State) := s.storage (Word.add hookSlot (Word.ofNatModulo 1))
/-- An account's balance slot, and the balance and supply words. -/
def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def supplyOf (s : Evm.State) := s.storage supplySlot

/-- "transfer above limit". -/
def aboveLimit : Evm.Bytes :=
  [116, 114, 97, 110, 115, 102, 101, 114, 32, 97, 98, 111, 118, 101, 32, 108, 105, 109, 105, 116]
/-- "recipient blocked". -/
def recipientBlocked : Evm.Bytes :=
  [114, 101, 99, 105, 112, 105, 101, 110, 116, 32, 98, 108, 111, 99, 107, 101, 100]
/-- "burning is disabled". -/
def burning : Evm.Bytes :=
  [98, 117, 114, 110, 105, 110, 103, 32, 105, 115, 32, 100, 105, 115, 97, 98, 108, 101, 100]
/-- "insufficient balance". -/
def insufficient : Evm.Bytes :=
  [105, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 32, 98, 97, 108, 97, 110, 99, 101]
/-- "not the owner". -/
def notOwner : Evm.Bytes := [110, 111, 116, 32, 116, 104, 101, 32, 111, 119, 110, 101, 114]

/-- keccak256("Transfer(address,address,uint256)"). -/
def transferTopic : Word :=
  Word.ofNatModulo 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

/-! The `Change` values the methods pass to `apply`, and the stored hook's value. -/

noncomputable abbrev changeTy : TypeSystem.Ty := .constructor (.declaration Sol.Main.change.Change.id)
noncomputable abbrev mintChange (to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.change.Change.id, 0⟩, [], [addressTy], changeTy⟩ [addressValue to]
noncomputable abbrev transferChange (sender to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.change.Change.id, 1⟩, [], [addressTy, addressTy], changeTy⟩
    [addressValue sender, addressValue to]
noncomputable abbrev burnChange (sender : Word) : Value :=
  .constructed ⟨⟨Sol.Main.change.Change.id, 2⟩, [], [addressTy], changeTy⟩ [addressValue sender]

/-- The hook value `apply` loads, at limit `w` and blocked address `b`. -/
noncomputable abbrev hookValue (w b : Word) : Value :=
  Hook.Stacked (Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b))) NB.NoBurn

/-- `emitTransfer`'s log: the amount at word 0, then `log3` of that word with the three topics. -/
def logged (s : Evm.State) (topic sender to amount : Word) : Evm.State :=
  { s with
    memory := Evm.writeWord s.memory 0 amount
    memorySize := max s.memorySize 32
    logs := s.logs ++ [⟨[topic, sender, to], Evm.wordBytes amount⟩] }

/-- The hooks' two messages, "transfer above limit" at the free pointer and "recipient blocked"
after it. -/
def hooksPassed (s : Evm.State) : Evm.State :=
  stringAllocation recipientBlocked (Word.ofNatModulo ((freePtr s).val + 64))
    (stringAllocation aboveLimit (freePtr s) s)

/-- A transfer: the hooks' two messages and "insufficient balance" after them, over the sender's
and then the recipient's balance write (the last mapping hash used the recipient), then the log. -/
def afterTransfer (s : Evm.State) (sender to amount : Word) : Evm.State :=
  logged (stringAllocation insufficient (Word.ofNatModulo ((freePtr s).val + 128))
      (stringAllocation recipientBlocked (Word.ofNatModulo ((freePtr s).val + 64))
        (stringAllocation aboveLimit (freePtr s)
          (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount)
            (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
              (hashMemory balancesSlot to s))))))
    transferTopic sender to amount

/-- A mint: the recipient's balance, then the supply, over the recipient's mapping hash, then the
log from address 0. The hooks pass a mint without a message. -/
def afterMint (s : Evm.State) (to amount : Word) : Evm.State :=
  logged (Evm.sstore supplySlot ((supplyOf s).add amount)
      (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s)))
    transferTopic Word.zero to amount

/-- `mint` by the owner: "not the owner" at the free pointer from `requireOwner`'s success path,
over `apply`'s two writes, then the log from address 0. -/
def afterOwnerMint (s : Evm.State) (to amount : Word) : Evm.State :=
  logged (stringAllocation notOwner (freePtr s)
      (Evm.sstore supplySlot ((supplyOf s).add amount)
        (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s))))
    transferTopic Word.zero to amount

/-- The state `MaxTransfer`'s revert leaves: "transfer above limit" at the free pointer. -/
def overState (s : Evm.State) : Evm.State :=
  messageState (freePtr s) aboveLimit (stringAllocation aboveLimit (freePtr s) s)

/-- The state `Blocked`'s revert leaves: "recipient blocked" after the limit's message. -/
def blockedState (s : Evm.State) : Evm.State :=
  messageState (Word.ofNatModulo ((freePtr s).val + 64)) recipientBlocked (hooksPassed s)

/-- The state `NoBurn`'s revert leaves: "burning is disabled" at the free pointer. -/
def burningState (s : Evm.State) : Evm.State :=
  messageState (freePtr s) burning (stringAllocation burning (freePtr s) s)

/-- The state a short balance's revert leaves: "insufficient balance" after the hooks' two
messages, over the sender's mapping hash. -/
def lowState (s : Evm.State) (sender : Word) : Evm.State :=
  messageState (Word.ofNatModulo ((freePtr s).val + 128)) insufficient
    (stringAllocation insufficient (Word.ofNatModulo ((freePtr s).val + 128))
      (stringAllocation recipientBlocked (Word.ofNatModulo ((freePtr s).val + 64))
        (stringAllocation aboveLimit (freePtr s) (hashMemory balancesSlot sender s))))

/-- The state `requireOwner`'s revert leaves: "not the owner" at the free pointer. -/
def notOwnerState (s : Evm.State) : Evm.State :=
  messageState (freePtr s) notOwner (stringAllocation notOwner (freePtr s) s)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! The hooks' `check`, one law per outcome. A `require` writes its message on the success path
too. `MaxTransfer`'s message is a transfer's first, and `Blocked`'s its second: a law whose message
can follow another's takes `[Allocated h.evm t c] [FreeMemory t n]`, and the stacked hooks' laws
take `[FreeMemory h.evm n]` with `room` for their messages' bytes. -/

/-- `MaxTransfer` passes a transfer within its limit, with its message allocated. -/
@[solcore_law] theorem checkMax_transfer (w sender to amount : Word) (h : Heap) (within : amount ≤ w)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots aboveLimit) ≤ n) :
    CallOutcome (invokeBody p (CheckMax.body p) []
      [MT.MaxTransfer (uintValue w), transferChange sender to, uintValue amount]) h
      (.ok .unit) (stringAllocation aboveLimit (freePtr h.evm) h.evm) := by
  simp only [aboveLimit] at room
  solcore_run CheckMax [aboveLimit, within, room]

@[solcore_law] theorem checkMax_over (w sender to amount : Word) (h : Heap) (over : ¬ amount ≤ w)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots aboveLimit) ≤ n) :
    CallOutcome (invokeBody p (CheckMax.body p) []
      [MT.MaxTransfer (uintValue w), transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert aboveLimit)))) (overState h.evm) := by
  simp only [aboveLimit] at room
  solcore_run CheckMax [overState, aboveLimit, over, room]

@[solcore_law] theorem checkMax_mint (w to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckMax.body p) [] [MT.MaxTransfer (uintValue w), mintChange to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckMax

@[solcore_law] theorem checkMax_burn (w sender amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckMax.body p) []
      [MT.MaxTransfer (uintValue w), burnChange sender, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckMax

@[solcore_law] theorem checkBlocked_transfer (b sender to amount : Word) (h : Heap) (allowed : to ≠ b)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots recipientBlocked) ≤ n) :
    CallOutcome (invokeBody p (CheckBlocked.body p) []
      [Bl.Blocked (addressValue b), transferChange sender to, uintValue amount]) h
      (.ok .unit) (stringAllocation recipientBlocked (freePtr h.evm) h.evm) := by
  simp only [recipientBlocked] at room
  solcore_run CheckBlocked [recipientBlocked, allowed, room]

/-- `Blocked` is the path's second message, so its revert places the message from the first's
state `t`, `c` bytes below it. -/
@[solcore_law] theorem checkBlocked_blocked (b sender amount : Word) (h : Heap)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots recipientBlocked) ≤ n) :
    CallOutcome (invokeBody p (CheckBlocked.body p) []
      [Bl.Blocked (addressValue b), transferChange sender b, uintValue amount]) h
      (.error (.fault (.halted (.revert recipientBlocked))))
      (messageState (Word.ofNatModulo ((freePtr t).val + c)) recipientBlocked
        (stringAllocation recipientBlocked (Word.ofNatModulo ((freePtr t).val + c)) h.evm)) := by
  have ptr := placed.ptr
  simp only [recipientBlocked] at room
  solcore_run CheckBlocked [recipientBlocked, ptr, room]

@[solcore_law] theorem checkBlocked_mint (b to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckBlocked.body p) []
      [Bl.Blocked (addressValue b), mintChange to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckBlocked

@[solcore_law] theorem checkBlocked_burn (b sender amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckBlocked.body p) []
      [Bl.Blocked (addressValue b), burnChange sender, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckBlocked

@[solcore_law] theorem checkNoBurn_transfer (sender to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckNoBurn.body p) [] [NB.NoBurn, transferChange sender to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckNoBurn

@[solcore_law] theorem checkNoBurn_mint (to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckNoBurn.body p) [] [NB.NoBurn, mintChange to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckNoBurn

@[solcore_law] theorem checkNoBurn_burn (sender amount : Word) (h : Heap)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots burning) ≤ n) :
    CallOutcome (invokeBody p (CheckNoBurn.body p) [] [NB.NoBurn, burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert burning)))) (burningState h.evm) := by
  simp only [burning] at room
  solcore_run CheckNoBurn [burningState, burning, room]

/-! `Stacked<MaxTransfer, Blocked>`'s `check`: `MaxTransfer`'s, then `Blocked`'s. -/

@[solcore_law] theorem checkInner_transfer (w b sender to amount : Word) (h : Heap) (within : amount ≤ w)
    (allowed : to ≠ b) {n : Nat} [FreeMemory h.evm n] (room : 128 ≤ n) :
    CallOutcome (invokeBody p (CheckInner.body p) CheckInner.evidence
      [Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b)),
        transferChange sender to, uintValue amount]) h
      (.ok .unit) (hooksPassed h.evm) := by
  have first : 0 + 32 * (1 + slots aboveLimit) ≤ n := by
    rw [show slots aboveLimit = 1 from rfl]; omega
  have second : 32 * (1 + slots aboveLimit) + 32 * (1 + slots recipientBlocked) ≤ n := by
    rw [show slots aboveLimit = 1 from rfl, show slots recipientBlocked = 1 from rfl]
    omega
  solcore_run CheckInner [hooksPassed, within, allowed, first, second]

@[solcore_law] theorem checkInner_over (w b sender to amount : Word) (h : Heap) (over : ¬ amount ≤ w)
    {n : Nat} [FreeMemory h.evm n] (room : 64 ≤ n) :
    CallOutcome (invokeBody p (CheckInner.body p) CheckInner.evidence
      [Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b)),
        transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert aboveLimit)))) (overState h.evm) := by
  have first : 0 + 32 * (1 + slots aboveLimit) ≤ n := by
    rw [show slots aboveLimit = 1 from rfl]; omega
  solcore_run CheckInner [over, first]

@[solcore_law] theorem checkInner_blocked (w b sender amount : Word) (h : Heap) (within : amount ≤ w)
    {n : Nat} [FreeMemory h.evm n] (room : 128 ≤ n) :
    CallOutcome (invokeBody p (CheckInner.body p) CheckInner.evidence
      [Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b)),
        transferChange sender b, uintValue amount]) h
      (.error (.fault (.halted (.revert recipientBlocked)))) (blockedState h.evm) := by
  have first : 0 + 32 * (1 + slots aboveLimit) ≤ n := by
    rw [show slots aboveLimit = 1 from rfl]; omega
  have second : 32 * (1 + slots aboveLimit) + 32 * (1 + slots recipientBlocked) ≤ n := by
    rw [show slots aboveLimit = 1 from rfl, show slots recipientBlocked = 1 from rfl]
    omega
  solcore_run CheckInner [blockedState, hooksPassed, within, first, second]

@[solcore_law] theorem checkInner_mint (w b to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckInner.body p) CheckInner.evidence
      [Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b)),
        mintChange to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckInner

@[solcore_law] theorem checkInner_burn (w b sender amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckInner.body p) CheckInner.evidence
      [Inner.Stacked (MT.MaxTransfer (uintValue w)) (Bl.Blocked (addressValue b)),
        burnChange sender, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckInner

/-! The stored hook's `check`: `Stacked<MaxTransfer, Blocked>`'s, then `NoBurn`'s. -/

@[solcore_law] theorem checkOuter_transfer (w b sender to amount : Word) (h : Heap) (within : amount ≤ w)
    (allowed : to ≠ b) {n : Nat} [FreeMemory h.evm n] (room : 128 ≤ n) :
    CallOutcome (invokeBody p (CheckOuter.body p) CheckOuter.evidence
      [hookValue w b, transferChange sender to, uintValue amount]) h
      (.ok .unit) (hooksPassed h.evm) := by
  solcore_run CheckOuter [within, allowed, room]

@[solcore_law] theorem checkOuter_over (w b sender to amount : Word) (h : Heap) (over : ¬ amount ≤ w)
    {n : Nat} [FreeMemory h.evm n] (room : 64 ≤ n) :
    CallOutcome (invokeBody p (CheckOuter.body p) CheckOuter.evidence
      [hookValue w b, transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert aboveLimit)))) (overState h.evm) := by
  solcore_run CheckOuter [over, room]

@[solcore_law] theorem checkOuter_blocked (w b sender amount : Word) (h : Heap) (within : amount ≤ w)
    {n : Nat} [FreeMemory h.evm n] (room : 128 ≤ n) :
    CallOutcome (invokeBody p (CheckOuter.body p) CheckOuter.evidence
      [hookValue w b, transferChange sender b, uintValue amount]) h
      (.error (.fault (.halted (.revert recipientBlocked)))) (blockedState h.evm) := by
  solcore_run CheckOuter [within, room]

@[solcore_law] theorem checkOuter_mint (w b to amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (CheckOuter.body p) CheckOuter.evidence
      [hookValue w b, mintChange to, uintValue amount]) h
      (.ok .unit) h.evm := by
  solcore_run CheckOuter

@[solcore_law] theorem checkOuter_burn (w b sender amount : Word) (h : Heap)
    {n : Nat} [FreeMemory h.evm n] (room : 64 ≤ n) :
    CallOutcome (invokeBody p (CheckOuter.body p) CheckOuter.evidence
      [hookValue w b, burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert burning)))) (burningState h.evm) := by
  have first : 0 + 32 * (1 + slots burning) ≤ n := by
    rw [show slots burning = 1 from rfl]; omega
  solcore_run CheckOuter [first]

/-! The contract's other functions. -/

@[solcore_law] theorem topic_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p Topic.instantiation [] [.string bs]) h
      (.ok (RepBytes32.encode (Evm.hashBytes bs))) h.evm := by
  solcore_run Topic [RepBytes32.encode, nominalWord]

@[solcore_law] theorem emitTransfer_law (topic sender to amount : Word) (h : Heap) :
    CallOutcome (applyFunction p EmitTransfer.instantiation []
      [RepBytes32.encode topic, addressValue sender, addressValue to, uintValue amount]) h
      (.ok .unit) (logged h.evm topic sender to amount) := by
  solcore_run EmitTransfer [logged]

@[solcore_law] theorem logTransfer_law (sender to amount : Word) (h : Heap) :
    CallOutcome (applyFunction p LogTransfer.instantiation []
      [addressValue sender, addressValue to, uintValue amount]) h
      (.ok .unit) (logged h.evm transferTopic sender to amount) := by
  solcore_run LogTransfer [transferTopic]

@[solcore_law] theorem ownerOf_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p OwnerOf.instantiation [] [Own.Ownable (addressValue w)]) h
      (.ok (addressValue w)) h.evm := by
  solcore_run OwnerOf

/-- The owner passes `requireOwner`, which leaves "not the owner" allocated. -/
@[solcore_law] theorem requireOwner_owner (w : Word) (h : Heap) (owner : Evm.caller h.evm = w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.ok .unit) (stringAllocation notOwner (freePtr h.evm) h.evm) := by
  subst w
  solcore_run RequireOwner [notOwner]

@[solcore_law] theorem requireOwner_other (w : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.error (.fault (.halted (.revert notOwner)))) (notOwnerState h.evm) := by
  solcore_run RequireOwner [notOwnerState, notOwner, other]

@[solcore_law] theorem transferred_other (w to : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Transferred.instantiation [] [Own.Ownable (addressValue w), addressValue to]) h
      (.error (.fault (.halted (.revert notOwner)))) (notOwnerState h.evm) := by
  solcore_run Transferred [other]

/-! `apply`: it loads the stored hook, with `Blocked`'s word clean, and runs its `check` first. -/

@[solcore_law] theorem apply_transfer (sender to amount : Word) (h : Heap) (clean : AddressClean (blockedOf h.evm))
    (within : amount ≤ limitOf h.evm) (allowed : to ≠ blockedOf h.evm)
    (apart : balanceSlot sender ≠ balanceSlot to) (bal : SubFits (balanceOf h.evm sender) amount)
    (room : AddFits (balanceOf h.evm to) amount) [FreeMemory h.evm 192] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.ok .unit) (afterTransfer h.evm sender to amount) := by
  have distinct := Ne.symm apart
  simp only [blockedOf, limitOf, balanceOf, balanceSlot] at clean within allowed distinct bal room
  solcore_run Apply [afterTransfer, hooksPassed, balanceOf, balanceSlot, insufficient, StdLaws.checkedResult,
    checkedState, guardedResult, guardedState, AddressClean, clean, within, allowed, bal, room]

@[solcore_law] theorem apply_transfer_over (sender to amount : Word) (h : Heap)
    (clean : AddressClean (blockedOf h.evm)) (over : ¬ amount ≤ limitOf h.evm) [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert aboveLimit)))) (overState h.evm) := by
  simp only [blockedOf, limitOf] at clean over
  solcore_run Apply [guardedResult, guardedState, AddressClean, clean, over]

@[solcore_law] theorem apply_transfer_blocked (sender to amount : Word) (h : Heap)
    (clean : AddressClean (blockedOf h.evm)) (within : amount ≤ limitOf h.evm) (blocked : to = blockedOf h.evm)
    [FreeMemory h.evm 128] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert recipientBlocked)))) (blockedState h.evm) := by
  subst blocked
  simp only [blockedOf, limitOf] at clean within ⊢
  solcore_run Apply [guardedResult, guardedState, AddressClean, clean, within]

@[solcore_law] theorem apply_transfer_low (sender to amount : Word) (h : Heap)
    (clean : AddressClean (blockedOf h.evm)) (within : amount ≤ limitOf h.evm) (allowed : to ≠ blockedOf h.evm)
    (low : ¬ amount ≤ balanceOf h.evm sender) [FreeMemory h.evm 192] :
    CallOutcome (applyFunction p Apply.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (lowState h.evm sender) := by
  simp only [blockedOf, limitOf, balanceOf, balanceSlot] at clean within allowed low
  solcore_run Apply [lowState, hooksPassed, insufficient, guardedResult, guardedState, AddressClean, clean, within,
    allowed, low]

@[solcore_law] theorem apply_mint (to amount : Word) (h : Heap) (clean : AddressClean (blockedOf h.evm))
    (apart : balanceSlot to ≠ supplySlot) (bal : AddFits (balanceOf h.evm to) amount)
    (supply : AddFits (supplyOf h.evm) amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [mintChange to, uintValue amount]) h
      (.ok .unit) (afterMint h.evm to amount) := by
  have distinct := Ne.symm apart
  simp only [blockedOf, balanceOf, balanceSlot, supplyOf] at clean distinct bal supply
  have zero : AddressClean Word.zero := by decide
  solcore_run Apply [afterMint, balanceOf, balanceSlot, supplyOf, StdLaws.checkedResult, checkedState,
    guardedResult, guardedState, AddressClean, clean, zero, bal, supply]

@[solcore_law] theorem apply_burn (sender amount : Word) (h : Heap) (clean : AddressClean (blockedOf h.evm))
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p Apply.instantiation [] [burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert burning)))) (burningState h.evm) := by
  simp only [blockedOf] at clean
  solcore_run Apply [guardedResult, guardedState, AddressClean, clean]

/-! The methods. -/

/-- Within the stored limit, to an address other than the stored blocked one, with the sender's
balance covering the amount and the recipient's room for it: both balances move and `Transfer` is
logged, with the three messages allocated. -/
theorem transfer_returns (to amount : Word) (s : Evm.State) (clean : AddressClean (blockedOf s))
    (within : amount ≤ limitOf s) (allowed : to ≠ blockedOf s)
    (apart : balanceSlot (Evm.caller s) ≠ balanceSlot to) (bal : SubFits (balanceOf s (Evm.caller s)) amount)
    (room : AddFits (balanceOf s to) amount) [FreeMemory s 192] :
    Returns p (Transfer.body p) [] [addressValue to, uintValue amount] s .unit
      (afterTransfer s (Evm.caller s) to amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Transfer [clean, within, allowed, apart, bal, room]

/-- Above the stored limit, `MaxTransfer` reverts first, with "transfer above limit"'s bytes. -/
theorem transfer_over (to amount : Word) (s : Evm.State) (clean : AddressClean (blockedOf s))
    (over : limitOf s < amount) [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s aboveLimit := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have exceeds := Fin.not_le.mpr over
  solcore_run Transfer [clean, exceeds]

/-- Within the limit, to the stored blocked address, `Blocked` reverts with "recipient blocked"'s
bytes. -/
theorem transfer_blocked (to amount : Word) (s : Evm.State) (clean : AddressClean (blockedOf s))
    (within : amount ≤ limitOf s) (blocked : to = blockedOf s) [FreeMemory s 128] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s recipientBlocked := by
  apply reverts_of_found_fault
  intro h start
  subst s
  -- `blocked` stays a hypothesis for the discharger: as a simp fact it would rewrite `to` first.
  solcore_run Transfer [clean, within]

/-- Past both hooks, a sender's balance below the amount reverts with "insufficient balance"'s
bytes. -/
theorem transfer_low (to amount : Word) (s : Evm.State) (clean : AddressClean (blockedOf s))
    (within : amount ≤ limitOf s) (allowed : to ≠ blockedOf s) (low : balanceOf s (Evm.caller s) < amount)
    [FreeMemory s 192] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  solcore_run Transfer [clean, within, allowed, lacks]

/-- `NoBurn` reverts every burn with "burning is disabled"'s bytes. -/
theorem burn_reverts (amount : Word) (s : Evm.State) (clean : AddressClean (blockedOf s)) [FreeMemory s 64] :
    Reverts p (Burn.body p) [] [uintValue amount] s burning := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Burn [clean]

/-- The owner mints when both additions fit: the recipient's balance and the supply rise and
`Transfer` from address 0 is logged, with "not the owner" allocated. -/
theorem mint_owner (to amount : Word) (s : Evm.State) (cleanOwner : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (clean : AddressClean (blockedOf s)) (apart : balanceSlot to ≠ supplySlot)
    (bal : AddFits (balanceOf s to) amount) (supply : AddFits (supplyOf s) amount) [FreeMemory s 64] :
    Returns p (Mint.body p) [] [addressValue to, uintValue amount] s .unit (afterOwnerMint s to amount) := by
  -- solcore_run's discharger does not simp callee laws' premises: those after requireOwner's allocation are restated.
  have clean' : AddressClean (blockedOf (stringAllocation notOwner (freePtr s) s)) := clean
  have bal' : AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := bal
  have supply' : AddFits (supplyOf (stringAllocation notOwner (freePtr s) s)) amount := supply
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at cleanOwner owner
  solcore_run Mint [afterOwnerMint, afterMint, balanceOf, supplyOf, guardedResult, guardedState, AddressClean,
    cleanOwner, owner, clean', apart, bal', supply']

/-- Anyone but the owner reverts `mint` with "not the owner"'s bytes. -/
theorem mint_other (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (other : Evm.caller s ≠ ownerOf s) [FreeMemory s 64] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, other]

/-- Anyone but the owner reverts `transferOwnership` with "not the owner"'s bytes. -/
theorem transferOwnership_other (to : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (other : Evm.caller s ≠ ownerOf s) [FreeMemory s 64] :
    Reverts p (TransferOwnership.body p) [] [addressValue to] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run TransferOwnership [guardedResult, guardedState, AddressClean, clean, other]

/-- `balanceOf(who)` returns the stored balance, over the mapping hash. -/
theorem balanceOf_returns (who : Word) (s : Evm.State) :
    Returns p (BalanceOf.body p) [] [addressValue who] s (uintValue (balanceOf s who))
      (hashMemory balancesSlot who s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run BalanceOf [balanceOf, balanceSlot]

/-- `totalSupply()` returns the stored supply. -/
theorem totalSupply_returns (s : Evm.State) :
    Returns p (TotalSupply.body p) [] [] s (uintValue (supplyOf s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run TotalSupply [supplyOf]

/-- `owner()` returns the stored owner, a clean address word. -/
theorem owner_returns (s : Evm.State) (clean : AddressClean (ownerOf s)) :
    Returns p (OwnerM.body p) [] [] s (addressValue (ownerOf s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean
  solcore_run OwnerM [ownerOf, guardedResult, guardedState, AddressClean, clean]

end

#print axioms checkMax_transfer
#print axioms checkMax_over
#print axioms checkMax_mint
#print axioms checkMax_burn
#print axioms checkBlocked_transfer
#print axioms checkBlocked_blocked
#print axioms checkBlocked_mint
#print axioms checkBlocked_burn
#print axioms checkNoBurn_transfer
#print axioms checkNoBurn_mint
#print axioms checkNoBurn_burn
#print axioms checkInner_transfer
#print axioms checkInner_over
#print axioms checkInner_blocked
#print axioms checkInner_mint
#print axioms checkInner_burn
#print axioms checkOuter_transfer
#print axioms checkOuter_over
#print axioms checkOuter_blocked
#print axioms checkOuter_mint
#print axioms checkOuter_burn
#print axioms topic_law
#print axioms emitTransfer_law
#print axioms logTransfer_law
#print axioms ownerOf_law
#print axioms requireOwner_owner
#print axioms requireOwner_other
#print axioms transferred_other
#print axioms apply_transfer
#print axioms apply_transfer_over
#print axioms apply_transfer_blocked
#print axioms apply_transfer_low
#print axioms apply_mint
#print axioms apply_burn
#print axioms transfer_returns
#print axioms transfer_over
#print axioms transfer_blocked
#print axioms transfer_low
#print axioms burn_reverts
#print axioms mint_owner
#print axioms mint_other
#print axioms transferOwnership_other
#print axioms balanceOf_returns
#print axioms totalSupply_returns
#print axioms owner_returns

end Solcore.Prove.BonusDoneTest.Token
