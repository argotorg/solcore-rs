import StdProofs
import Sol.Main

/-! extensions' token, the modules `Token`, `erc20core`, `pausable`, `capped` and `ownable` of
`Sol.Main`, proved with std's laws and the laws `solcore_storage_derived` gives for the stored
`Ownable`, `Pausable` and `Capped`. The paused flag, the cap and the owner are the words at their
slots: the flag loads as `bool` (any word but 0 reads `true`), and the owner's load takes
`AddressClean` of its word. Every balance change goes through `update`: `requireNotPaused`, then
`erc20core.apply` with the stored mapping passed by its reference, the supply written back, then
`requireWithinCap`. Each `require` writes its message on the success path too, so a transfer has
"paused", "insufficient balance" and "cap exceeded" allocated, in that order. The cap is read after
the balance writes, so a path that reaches `requireWithinCap` takes each written balance slot apart
from the cap's. Each law and method theorem is one `solcore_run` with definitions and facts, and
`FreeMemory s n` is the only memory premise, `n` the bytes the path's messages take. -/

namespace Solcore.Prove.ExtensionsTest.Token
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (stringAllocation storageRef)
open Evm.StringMemory (slots)

-- One line per stored data type.
solcore_storage_derived Sol.Main.ownable.Ownable as Own
solcore_storage_derived Sol.Main.pausable.Pausable as Pz
solcore_storage_derived Sol.Main.capped.Capped as Cp

solcore_field Sol.Main.Token.Token.contract["ownable"] as OwnableField, ownableSlot
solcore_field Sol.Main.Token.Token.contract["pausable"] as PausableField, pausableSlot
solcore_field Sol.Main.Token.Token.contract["capped"] as CappedField, cappedSlot
solcore_field Sol.Main.Token.Token.contract["balances"] as Balances, balancesSlot
solcore_field Sol.Main.Token.Token.contract["supply"] as Supply, supplySlot

solcore_prepare Sol.Main.ownable.ownerOf.definition as OwnerOf
solcore_prepare Sol.Main.ownable.requireOwner.definition as RequireOwner
solcore_prepare Sol.Main.ownable.transferred.definition as Transferred
solcore_prepare Sol.Main.pausable.pauseState.definition as PauseState
solcore_prepare Sol.Main.pausable.isPaused.definition as IsPaused
solcore_prepare Sol.Main.pausable.requireNotPaused.definition as RequireNotPaused
solcore_prepare Sol.Main.capped.requireWithinCap.definition as RequireWithinCap
solcore_prepare Sol.Main.erc20core.debit.definition as Debit
solcore_prepare Sol.Main.erc20core.apply.definition as Apply
solcore_prepare Sol.Main.Token.Token.contract["update"] as Update
solcore_prepare Sol.Main.Token.Token.contract["transfer"] as Transfer
solcore_prepare Sol.Main.Token.Token.contract["mint"] as Mint
solcore_prepare Sol.Main.Token.Token.contract["burn"] as Burn
solcore_prepare Sol.Main.Token.Token.contract["balanceOf"] as BalanceOf
solcore_prepare Sol.Main.Token.Token.contract["totalSupply"] as TotalSupply
solcore_prepare Sol.Main.Token.Token.contract["pause"] as Pause
solcore_prepare Sol.Main.Token.Token.contract["unpause"] as Unpause
solcore_prepare Sol.Main.Token.Token.contract["paused"] as PausedM
solcore_prepare Sol.Main.Token.Token.contract["owner"] as OwnerM
solcore_prepare Sol.Main.Token.Token.contract["transferOwnership"] as TransferOwnership

/-- The owner word, the paused flag's word and the cap. -/
def ownerOf (s : Evm.State) := s.storage ownableSlot
def pausedOf (s : Evm.State) := s.storage pausableSlot
def capOf (s : Evm.State) := s.storage cappedSlot
/-- An account's balance slot, and the balance and supply words. -/
def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)
def supplyOf (s : Evm.State) := s.storage supplySlot

/-- "not the owner". -/
def notOwner : Evm.Bytes := [110, 111, 116, 32, 116, 104, 101, 32, 111, 119, 110, 101, 114]
/-- "paused". -/
def pausedMessage : Evm.Bytes := [112, 97, 117, 115, 101, 100]
/-- "insufficient balance". -/
def insufficient : Evm.Bytes :=
  [105, 110, 115, 117, 102, 102, 105, 99, 105, 101, 110, 116, 32, 98, 97, 108, 97, 110, 99, 101]
/-- "cap exceeded". -/
def capExceeded : Evm.Bytes := [99, 97, 112, 32, 101, 120, 99, 101, 101, 100, 101, 100]

/-! The values the methods pass: the stored mapping's reference and the `Change`s. -/

noncomputable abbrev balancesRef (m : Word) : Value := storageRef Sol.Std.std.storage.id (mapType addressTy uintTy) m
noncomputable abbrev changeTy : TypeSystem.Ty := .constructor (.declaration Sol.Main.erc20core.Change.id)
noncomputable abbrev mintChange (to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.erc20core.Change.id, 0⟩, [], [addressTy], changeTy⟩ [addressValue to]
noncomputable abbrev transferChange (sender to : Word) : Value :=
  .constructed ⟨⟨Sol.Main.erc20core.Change.id, 1⟩, [], [addressTy, addressTy], changeTy⟩
    [addressValue sender, addressValue to]
noncomputable abbrev burnChange (sender : Word) : Value :=
  .constructed ⟨⟨Sol.Main.erc20core.Change.id, 2⟩, [], [addressTy], changeTy⟩ [addressValue sender]

/-! The states the paths leave. -/

/-- The state a revert with message `bs` at `s`'s free pointer leaves. -/
def revertState (bs : Evm.Bytes) (s : Evm.State) : Evm.State :=
  messageState (freePtr s) bs (stringAllocation bs (freePtr s) s)

/-- `update`'s state past `requireNotPaused`: "paused" allocated. -/
def pausedPassed (s : Evm.State) : Evm.State := stringAllocation pausedMessage (freePtr s) s

/-- A transfer through `update`: the sender's debit, then the recipient's credit (the last mapping
hash used the recipient), then the supply written back unchanged; "paused", "insufficient
balance" and "cap exceeded" allocated. -/
def afterTransfer (s : Evm.State) (sender to amount : Word) : Evm.State :=
  stringAllocation capExceeded (Word.ofNatModulo ((freePtr s).val + 128))
    (stringAllocation insufficient (Word.ofNatModulo ((freePtr s).val + 64))
      (stringAllocation pausedMessage (freePtr s)
        (Evm.sstore supplySlot (supplyOf s)
          (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount)
            (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
              (hashMemory balancesSlot to s))))))

/-- A mint through `update`: the recipient's credit, then the raised supply; "paused" and
"cap exceeded" allocated. -/
def afterMint (s : Evm.State) (to amount : Word) : Evm.State :=
  stringAllocation capExceeded (Word.ofNatModulo ((freePtr s).val + 64))
    (stringAllocation pausedMessage (freePtr s)
      (Evm.sstore supplySlot ((supplyOf s).add amount)
        (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s))))

/-- A burn through `update`: the sender's debit, then the lowered supply; "paused", "insufficient
balance" and "cap exceeded" allocated. -/
def afterBurn (s : Evm.State) (sender amount : Word) : Evm.State :=
  stringAllocation capExceeded (Word.ofNatModulo ((freePtr s).val + 128))
    (stringAllocation insufficient (Word.ofNatModulo ((freePtr s).val + 64))
      (stringAllocation pausedMessage (freePtr s)
        (Evm.sstore supplySlot ((supplyOf s).sub amount)
          (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount)
            (hashMemory balancesSlot sender s)))))

/-- `mint` by the owner: "not the owner" from `requireOwner`'s success path, then `update`'s mint. -/
def afterOwnerMint (s : Evm.State) (to amount : Word) : Evm.State :=
  stringAllocation capExceeded (Word.ofNatModulo ((freePtr s).val + 128))
    (stringAllocation pausedMessage (Word.ofNatModulo ((freePtr s).val + 64))
      (stringAllocation notOwner (freePtr s)
        (Evm.sstore supplySlot ((supplyOf s).add amount)
          (Evm.sstore (balanceSlot to) ((balanceOf s to).add amount) (hashMemory balancesSlot to s)))))

/-- `pause` or `unpause` by the owner: the flag's word written, "not the owner" allocated. -/
def flagWritten (s : Evm.State) (b : Bool) : Evm.State :=
  stringAllocation notOwner (freePtr s) (Evm.sstore pausableSlot (flagWord b) s)

/-- `transferOwnership` by the owner: the owner word written, "not the owner" allocated. -/
def ownerWritten (s : Evm.State) (to : Word) : Evm.State :=
  stringAllocation notOwner (freePtr s) (Evm.sstore ownableSlot to s)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! `ownable`. `requireOwner` is a method's first check, so its laws take `[FreeMemory h.evm n]`. -/

@[solcore_law] theorem ownerOf_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p OwnerOf.instantiation [] [Own.Ownable (addressValue w)]) h
      (.ok (addressValue w)) h.evm := by
  solcore_run OwnerOf

/-- The owner passes `requireOwner`, which leaves "not the owner" allocated. -/
@[solcore_law] theorem requireOwner_owner (w : Word) (h : Heap) (owner : Evm.caller h.evm = w)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots notOwner) ≤ n) :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.ok .unit) (stringAllocation notOwner (freePtr h.evm) h.evm) := by
  subst w
  simp only [notOwner] at room
  solcore_run RequireOwner [notOwner, room]

@[solcore_law] theorem requireOwner_other (w : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots notOwner) ≤ n) :
    CallOutcome (applyFunction p RequireOwner.instantiation [] [Own.Ownable (addressValue w)]) h
      (.error (.fault (.halted (.revert notOwner)))) (revertState notOwner h.evm) := by
  simp only [notOwner] at room
  solcore_run RequireOwner [revertState, notOwner, other, room]

@[solcore_law] theorem transferred_owner (w to : Word) (h : Heap) (owner : Evm.caller h.evm = w)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots notOwner) ≤ n) :
    CallOutcome (applyFunction p Transferred.instantiation [] [Own.Ownable (addressValue w), addressValue to]) h
      (.ok (Own.Ownable (addressValue to))) (stringAllocation notOwner (freePtr h.evm) h.evm) := by
  solcore_run Transferred [owner, room]

@[solcore_law] theorem transferred_other (w to : Word) (h : Heap) (other : Evm.caller h.evm ≠ w)
    {n : Nat} [FreeMemory h.evm n] (room : 0 + 32 * (1 + slots notOwner) ≤ n) :
    CallOutcome (applyFunction p Transferred.instantiation [] [Own.Ownable (addressValue w), addressValue to]) h
      (.error (.fault (.halted (.revert notOwner)))) (revertState notOwner h.evm) := by
  solcore_run Transferred [other, room]

/-! `pausable`. `requireNotPaused` is `update`'s first check, which can follow `requireOwner`'s. A
law whose message can follow another's takes `[Allocated h.evm t c] [FreeMemory t n]`. -/

@[solcore_law] theorem pauseState_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p PauseState.instantiation [] [.bool b]) h (.ok (Pz.Pausable (.bool b))) h.evm := by
  solcore_run PauseState

@[solcore_law] theorem isPaused_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p IsPaused.instantiation [] [Pz.Pausable (.bool b)]) h (.ok (.bool b)) h.evm := by
  solcore_run IsPaused

@[solcore_law] theorem requireNotPaused_open (b : Bool) (h : Heap) (open_ : b = false)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots pausedMessage) ≤ n) :
    CallOutcome (applyFunction p RequireNotPaused.instantiation [] [Pz.Pausable (.bool b)]) h
      (.ok .unit) (stringAllocation pausedMessage (freePtr h.evm) h.evm) := by
  subst open_
  simp only [pausedMessage] at room
  solcore_run RequireNotPaused [pausedMessage, room]

@[solcore_law] theorem requireNotPaused_paused (b : Bool) (h : Heap) (paused : b = true)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots pausedMessage) ≤ n) :
    CallOutcome (applyFunction p RequireNotPaused.instantiation [] [Pz.Pausable (.bool b)]) h
      (.error (.fault (.halted (.revert pausedMessage)))) (revertState pausedMessage h.evm) := by
  subst paused
  have ptr := placed.ptr
  simp only [pausedMessage] at room
  solcore_run RequireNotPaused [revertState, pausedMessage, ptr, room]

/-! `capped`. -/

@[solcore_law] theorem requireWithinCap_within (cap supply : Word) (h : Heap) (within : supply ≤ cap)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots capExceeded) ≤ n) :
    CallOutcome (applyFunction p RequireWithinCap.instantiation [] [Cp.Capped (uintValue cap), uintValue supply]) h
      (.ok .unit) (stringAllocation capExceeded (freePtr h.evm) h.evm) := by
  simp only [capExceeded] at room
  solcore_run RequireWithinCap [capExceeded, within, room]

@[solcore_law] theorem requireWithinCap_over (cap supply : Word) (h : Heap) (over : ¬ supply ≤ cap)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots capExceeded) ≤ n) :
    CallOutcome (applyFunction p RequireWithinCap.instantiation [] [Cp.Capped (uintValue cap), uintValue supply]) h
      (.error (.fault (.halted (.revert capExceeded)))) (revertState capExceeded h.evm) := by
  have ptr := placed.ptr
  simp only [capExceeded] at room
  solcore_run RequireWithinCap [revertState, capExceeded, ptr, over, room]

/-! `erc20core`: `debit` and `apply`, over the mapping's reference `m`. -/

@[solcore_law] theorem debit_law (m sender amount : Word) (h : Heap)
    (bal : SubFits (h.evm.storage (mapSlot m sender)) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Debit.instantiation [] [balancesRef m, addressValue sender, uintValue amount]) h
      (.ok .unit) (stringAllocation insufficient (freePtr h.evm)
        (Evm.sstore (mapSlot m sender) ((h.evm.storage (mapSlot m sender)).sub amount) (hashMemory m sender h.evm))) := by
  have ptr := placed.ptr
  have low : c ≤ n := Nat.le_trans (Nat.le_add_right _ _) room
  simp only [insufficient] at room
  solcore_run Debit [insufficient, StdLaws.checkedResult, checkedState, ptr, low, bal, room]

@[solcore_law] theorem debit_low (m sender amount : Word) (h : Heap)
    (low : ¬ amount ≤ h.evm.storage (mapSlot m sender))
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (room : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Debit.instantiation [] [balancesRef m, addressValue sender, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (revertState insufficient (hashMemory m sender h.evm)) := by
  have ptr := placed.ptr
  have below : c ≤ n := Nat.le_trans (Nat.le_add_right _ _) room
  simp only [insufficient] at room
  solcore_run Debit [revertState, insufficient, ptr, below, low, room]

@[solcore_law] theorem apply_mint (m supply to amount : Word) (h : Heap)
    (bal : AddFits (h.evm.storage (mapSlot m to)) amount) (fits : AddFits supply amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [balancesRef m, uintValue supply, mintChange to, uintValue amount]) h
      (.ok (uintValue (supply.add amount)))
      (Evm.sstore (mapSlot m to) ((h.evm.storage (mapSlot m to)).add amount) (hashMemory m to h.evm)) := by
  solcore_run Apply [StdLaws.checkedResult, checkedState, bal, fits]

@[solcore_law] theorem apply_mint_balanceOverflow (m supply to amount : Word) (h : Heap)
    (over : ¬ AddFits (h.evm.storage (mapSlot m to)) amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [balancesRef m, uintValue supply, mintChange to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode))))) (panicState arithmeticCode (hashMemory m to h.evm)) := by
  solcore_run Apply [StdLaws.checkedResult, checkedState, over]

@[solcore_law] theorem apply_mint_supplyOverflow (m supply to amount : Word) (h : Heap)
    (bal : AddFits (h.evm.storage (mapSlot m to)) amount) (over : ¬ AddFits supply amount) :
    CallOutcome (applyFunction p Apply.instantiation [] [balancesRef m, uintValue supply, mintChange to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode)))))
      (panicState arithmeticCode
        (Evm.sstore (mapSlot m to) ((h.evm.storage (mapSlot m to)).add amount) (hashMemory m to h.evm))) := by
  solcore_run Apply [StdLaws.checkedResult, checkedState, bal, over]

@[solcore_law] theorem apply_transfer (m supply sender to amount : Word) (h : Heap)
    (apart : mapSlot m sender ≠ mapSlot m to) (bal : SubFits (h.evm.storage (mapSlot m sender)) amount)
    (room : AddFits (h.evm.storage (mapSlot m to)) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (space : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Apply.instantiation []
      [balancesRef m, uintValue supply, transferChange sender to, uintValue amount]) h
      (.ok (uintValue supply)) (stringAllocation insufficient (freePtr h.evm)
        (Evm.sstore (mapSlot m to) ((h.evm.storage (mapSlot m to)).add amount)
          (Evm.sstore (mapSlot m sender) ((h.evm.storage (mapSlot m sender)).sub amount)
            (hashMemory m to h.evm)))) := by
  have distinct := Ne.symm apart
  have ptr := placed.ptr
  have low : c ≤ n := Nat.le_trans (Nat.le_add_right _ _) space
  solcore_run Apply [StdLaws.checkedResult, checkedState, ptr, low, distinct, bal, room, space]

@[solcore_law] theorem apply_transfer_low (m supply sender to amount : Word) (h : Heap)
    (low : ¬ amount ≤ h.evm.storage (mapSlot m sender))
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (space : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Apply.instantiation []
      [balancesRef m, uintValue supply, transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (revertState insufficient (hashMemory m sender h.evm)) := by
  solcore_run Apply [low, space]

@[solcore_law] theorem apply_transfer_overflow (m supply sender to amount : Word) (h : Heap)
    (apart : mapSlot m sender ≠ mapSlot m to) (bal : SubFits (h.evm.storage (mapSlot m sender)) amount)
    (over : ¬ AddFits (h.evm.storage (mapSlot m to)) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n]
    (space : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Apply.instantiation []
      [balancesRef m, uintValue supply, transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode)))))
      (panicState arithmeticCode (stringAllocation insufficient (freePtr h.evm)
        (Evm.sstore (mapSlot m sender) ((h.evm.storage (mapSlot m sender)).sub amount) (hashMemory m to h.evm)))) := by
  have distinct := Ne.symm apart
  have ptr := placed.ptr
  have low : c ≤ n := Nat.le_trans (Nat.le_add_right _ _) space
  solcore_run Apply [StdLaws.checkedResult, checkedState, ptr, low, distinct, bal, over, space]

@[solcore_law] theorem apply_burn (m supply sender amount : Word) (h : Heap)
    (bal : SubFits (h.evm.storage (mapSlot m sender)) amount) (fits : SubFits supply amount)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (space : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Apply.instantiation [] [balancesRef m, uintValue supply, burnChange sender, uintValue amount]) h
      (.ok (uintValue (supply.sub amount))) (stringAllocation insufficient (freePtr h.evm)
        (Evm.sstore (mapSlot m sender) ((h.evm.storage (mapSlot m sender)).sub amount) (hashMemory m sender h.evm))) := by
  solcore_run Apply [StdLaws.checkedResult, checkedState, bal, fits, space]

@[solcore_law] theorem apply_burn_low (m supply sender amount : Word) (h : Heap)
    (low : ¬ amount ≤ h.evm.storage (mapSlot m sender))
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n]
    (space : c + 32 * (1 + slots insufficient) ≤ n) :
    CallOutcome (applyFunction p Apply.instantiation [] [balancesRef m, uintValue supply, burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient)))) (revertState insufficient (hashMemory m sender h.evm)) := by
  solcore_run Apply [low, space]

/-! `update`, the contract's one path to the balances and the supply. In `mint` it follows
`requireOwner`'s message, so its laws take `[Allocated h.evm t c] [FreeMemory t n]` with room for
its own messages, and their premises on storage are stated at `h.evm`. -/

@[solcore_law] theorem update_transfer (sender to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (apart : balanceSlot sender ≠ balanceSlot to)
    (bal : SubFits (balanceOf h.evm sender) amount) (room : AddFits (balanceOf h.evm to) amount)
    (capSender : balanceSlot sender ≠ cappedSlot) (capTo : balanceSlot to ≠ cappedSlot)
    (within : supplyOf h.evm ≤ capOf h.evm)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 192 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [transferChange sender to, uintValue amount]) h
      (.ok .unit) (afterTransfer h.evm sender to amount) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl]; omega
  have third : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) +
      32 * (1 + slots capExceeded) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl,
      show slots capExceeded = 1 from rfl]; omega
  have distinctSender := Ne.symm capSender
  have distinctTo := Ne.symm capTo
  simp only [pausedOf, balanceSlot, balanceOf, supplyOf, capOf] at open_ apart bal room distinctSender distinctTo within
  -- solcore_run's discharger does not simp callee laws' premises: apply's, after "paused"'s allocation, are restated.
  have bal' : SubFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot sender)) amount := bal
  have room' : AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := room
  solcore_run Update [afterTransfer, balanceOf, balanceSlot, supplyOf, ptr, low, first, second, third, open_, apart,
    bal', room', distinctSender, distinctTo, within]

@[solcore_law] theorem update_mint (to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (bal : AddFits (balanceOf h.evm to) amount)
    (fits : AddFits (supplyOf h.evm) amount) (capTo : balanceSlot to ≠ cappedSlot)
    (within : (supplyOf h.evm).add amount ≤ capOf h.evm)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 128 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [mintChange to, uintValue amount]) h
      (.ok .unit) (afterMint h.evm to amount) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots capExceeded) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots capExceeded = 1 from rfl]; omega
  have distinctTo := Ne.symm capTo
  simp only [pausedOf, balanceSlot, balanceOf, supplyOf, capOf] at open_ bal fits distinctTo within
  have bal' : AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := bal
  solcore_run Update [afterMint, balanceOf, balanceSlot, supplyOf, ptr, low, first, second, open_, bal', fits,
    distinctTo, within]

@[solcore_law] theorem update_paused (change : Value) (amount : Word) (h : Heap)
    (paused : pausedOf h.evm ≠ Word.zero)
    {t : Evm.State} {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (space : c + 64 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [change, uintValue amount]) h
      (.error (.fault (.halted (.revert pausedMessage)))) (revertState pausedMessage h.evm) := by
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  simp only [pausedOf] at paused
  solcore_run Update [first, paused]

@[solcore_law] theorem update_transfer_low (sender to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (low : ¬ amount ≤ balanceOf h.evm sender)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 128 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient))))
      (revertState insufficient (hashMemory balancesSlot sender (pausedPassed h.evm))) := by
  have ptr := placed.ptr
  have below : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl]; omega
  simp only [pausedOf, balanceOf, balanceSlot] at open_ low
  have low' : ¬ amount ≤ (stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot sender) := low
  solcore_run Update [pausedPassed, ptr, below, first, second, open_, low']

@[solcore_law] theorem update_transfer_overflow (sender to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (apart : balanceSlot sender ≠ balanceSlot to)
    (bal : SubFits (balanceOf h.evm sender) amount) (over : ¬ AddFits (balanceOf h.evm to) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 128 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [transferChange sender to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode)))))
      (panicState arithmeticCode (stringAllocation insufficient (freePtr (pausedPassed h.evm))
        (Evm.sstore (balanceSlot sender) ((balanceOf h.evm sender).sub amount)
          (hashMemory balancesSlot to (pausedPassed h.evm))))) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl]; omega
  simp only [pausedOf, balanceSlot, balanceOf] at open_ apart bal over
  have bal' : SubFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot sender)) amount := bal
  have over' : ¬ AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := over
  solcore_run Update [pausedPassed, balanceOf, balanceSlot, ptr, low, first, second, open_, apart, bal', over']

@[solcore_law] theorem update_mint_over (to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (bal : AddFits (balanceOf h.evm to) amount)
    (fits : AddFits (supplyOf h.evm) amount) (capTo : balanceSlot to ≠ cappedSlot)
    (over : ¬ (supplyOf h.evm).add amount ≤ capOf h.evm)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 128 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [mintChange to, uintValue amount]) h
      (.error (.fault (.halted (.revert capExceeded))))
      (revertState capExceeded (Evm.sstore supplySlot ((supplyOf h.evm).add amount)
        (Evm.sstore (balanceSlot to) ((balanceOf h.evm to).add amount)
          (hashMemory balancesSlot to (pausedPassed h.evm))))) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots capExceeded) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots capExceeded = 1 from rfl]; omega
  have distinctTo := Ne.symm capTo
  simp only [pausedOf, balanceSlot, balanceOf, supplyOf, capOf] at open_ bal fits distinctTo over
  have bal' : AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := bal
  solcore_run Update [revertState, pausedPassed, balanceOf, balanceSlot, supplyOf, ptr, low, first, second, open_,
    bal', fits, distinctTo, over]

@[solcore_law] theorem update_mint_balanceOverflow (to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (over : ¬ AddFits (balanceOf h.evm to) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 64 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [mintChange to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode)))))
      (panicState arithmeticCode (hashMemory balancesSlot to (pausedPassed h.evm))) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  simp only [pausedOf, balanceSlot, balanceOf] at open_ over
  have over' : ¬ AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := over
  solcore_run Update [pausedPassed, ptr, low, first, open_, over']

@[solcore_law] theorem update_mint_supplyOverflow (to amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (bal : AddFits (balanceOf h.evm to) amount)
    (over : ¬ AddFits (supplyOf h.evm) amount)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 64 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [mintChange to, uintValue amount]) h
      (.error (.fault (.halted (.revert (panicBytes arithmeticCode)))))
      (panicState arithmeticCode (Evm.sstore (balanceSlot to) ((balanceOf h.evm to).add amount)
        (hashMemory balancesSlot to (pausedPassed h.evm)))) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  simp only [pausedOf, balanceSlot, balanceOf, supplyOf] at open_ bal over
  have bal' : AddFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot to)) amount := bal
  solcore_run Update [pausedPassed, balanceOf, balanceSlot, ptr, low, first, open_, bal', over]

@[solcore_law] theorem update_burn (sender amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (bal : SubFits (balanceOf h.evm sender) amount)
    (fits : SubFits (supplyOf h.evm) amount) (capSender : balanceSlot sender ≠ cappedSlot)
    (within : (supplyOf h.evm).sub amount ≤ capOf h.evm)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 192 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [burnChange sender, uintValue amount]) h
      (.ok .unit) (afterBurn h.evm sender amount) := by
  have ptr := placed.ptr
  have low : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl]; omega
  have third : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) +
      32 * (1 + slots capExceeded) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl,
      show slots capExceeded = 1 from rfl]; omega
  have distinctSender := Ne.symm capSender
  simp only [pausedOf, balanceSlot, balanceOf, supplyOf, capOf] at open_ bal fits distinctSender within
  have bal' : SubFits ((stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot sender)) amount := bal
  solcore_run Update [afterBurn, balanceOf, balanceSlot, supplyOf, ptr, low, first, second, third, open_, bal', fits,
    distinctSender, within]

@[solcore_law] theorem update_burn_low (sender amount : Word) (h : Heap)
    (open_ : pausedOf h.evm = Word.zero) (low : ¬ amount ≤ balanceOf h.evm sender)
    {t : Evm.State} {c n : Nat} [placed : Allocated h.evm t c] [FreeMemory t n] (space : c + 128 ≤ n) :
    CallOutcome (applyFunction p Update.instantiation [] [burnChange sender, uintValue amount]) h
      (.error (.fault (.halted (.revert insufficient))))
      (revertState insufficient (hashMemory balancesSlot sender (pausedPassed h.evm))) := by
  have ptr := placed.ptr
  have below : c ≤ n := by omega
  have first : c + 32 * (1 + slots pausedMessage) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl]; omega
  have second : c + 32 * (1 + slots pausedMessage) + 32 * (1 + slots insufficient) ≤ n := by
    rw [show slots pausedMessage = 1 from rfl, show slots insufficient = 1 from rfl]; omega
  simp only [pausedOf, balanceOf, balanceSlot] at open_ low
  have low' : ¬ amount ≤ (stringAllocation pausedMessage (Word.ofNatModulo ((freePtr t).val + c)) h.evm).storage
      (mapSlot balancesSlot sender) := low
  solcore_run Update [pausedPassed, ptr, below, first, second, open_, low']

/-! The methods. -/

/-- Not paused, with the sender's balance covering the amount, the recipient's room for it and the
supply within the cap: both balances move and the supply is written back. -/
theorem transfer_returns (to amount : Word) (s : Evm.State) (open_ : pausedOf s = Word.zero)
    (apart : balanceSlot (Evm.caller s) ≠ balanceSlot to) (bal : SubFits (balanceOf s (Evm.caller s)) amount)
    (room : AddFits (balanceOf s to) amount) (capSender : balanceSlot (Evm.caller s) ≠ cappedSlot)
    (capTo : balanceSlot to ≠ cappedSlot) (within : supplyOf s ≤ capOf s) [FreeMemory s 192] :
    Returns p (Transfer.body p) [] [addressValue to, uintValue amount] s .unit
      (afterTransfer s (Evm.caller s) to amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Transfer [open_, apart, bal, room, capSender, capTo, within]

/-- While paused, `transfer` reverts first with "paused"'s bytes. -/
theorem transfer_paused (to amount : Word) (s : Evm.State) (paused : pausedOf s ≠ Word.zero) [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s pausedMessage := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Transfer [paused]

/-- Not paused, a sender's balance below the amount reverts with "insufficient balance"'s bytes. -/
theorem transfer_low (to amount : Word) (s : Evm.State) (open_ : pausedOf s = Word.zero)
    (low : balanceOf s (Evm.caller s) < amount) [FreeMemory s 128] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  solcore_run Transfer [open_, lacks]

/-- Not paused and with the sender's balance covering the amount, a recipient's balance that would
overflow reverts with the arithmetic panic. -/
theorem transfer_overflow (to amount : Word) (s : Evm.State) (open_ : pausedOf s = Word.zero)
    (apart : balanceSlot (Evm.caller s) ≠ balanceSlot to) (bal : SubFits (balanceOf s (Evm.caller s)) amount)
    (over : ¬ AddFits (balanceOf s to) amount) [FreeMemory s 128] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Transfer [open_, apart, bal, over]

/-- The owner mints when not paused, both additions fit and the new supply is within the cap. -/
theorem mint_owner (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (open_ : pausedOf s = Word.zero) (bal : AddFits (balanceOf s to) amount)
    (fits : AddFits (supplyOf s) amount) (capTo : balanceSlot to ≠ cappedSlot)
    (within : (supplyOf s).add amount ≤ capOf s) [FreeMemory s 192] :
    Returns p (Mint.body p) [] [addressValue to, uintValue amount] s .unit (afterOwnerMint s to amount) := by
  -- solcore_run's discharger does not simp callee laws' premises: update's, after requireOwner's allocation, are restated.
  have open' : pausedOf (stringAllocation notOwner (freePtr s) s) = Word.zero := open_
  have bal' : AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := bal
  have fits' : AddFits (supplyOf (stringAllocation notOwner (freePtr s) s)) amount := fits
  have within' : (supplyOf (stringAllocation notOwner (freePtr s) s)).add amount ≤
      capOf (stringAllocation notOwner (freePtr s) s) := within
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [afterOwnerMint, afterMint, balanceOf, supplyOf, guardedResult, guardedState, AddressClean,
    clean, owner, open', bal', fits', capTo, within']

/-- The cap holds on mint: by the owner, not paused, with both additions fitting, a new supply
above the stored cap reverts with "cap exceeded"'s bytes. -/
theorem mint_capExceeded (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (open_ : pausedOf s = Word.zero) (bal : AddFits (balanceOf s to) amount)
    (fits : AddFits (supplyOf s) amount) (capTo : balanceSlot to ≠ cappedSlot)
    (over : capOf s < (supplyOf s).add amount) [FreeMemory s 192] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s capExceeded := by
  have open' : pausedOf (stringAllocation notOwner (freePtr s) s) = Word.zero := open_
  have bal' : AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := bal
  have fits' : AddFits (supplyOf (stringAllocation notOwner (freePtr s) s)) amount := fits
  have over' : ¬ (supplyOf (stringAllocation notOwner (freePtr s) s)).add amount ≤
      capOf (stringAllocation notOwner (freePtr s) s) := Fin.not_le.mpr over
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, owner, open', bal', fits', capTo, over']

/-- Anyone but the owner reverts `mint` first with "not the owner"'s bytes. -/
theorem mint_other (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (other : Evm.caller s ≠ ownerOf s) [FreeMemory s 64] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, other]

/-- By the owner while paused, `mint` reverts with "paused"'s bytes. -/
theorem mint_paused (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (paused : pausedOf s ≠ Word.zero) [FreeMemory s 128] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s pausedMessage := by
  have paused' : pausedOf (stringAllocation notOwner (freePtr s) s) ≠ Word.zero := paused
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, owner, paused']

/-- By the owner, not paused, a recipient's balance that would overflow reverts with the arithmetic
panic. -/
theorem mint_balanceOverflow (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (open_ : pausedOf s = Word.zero) (over : ¬ AddFits (balanceOf s to) amount)
    [FreeMemory s 128] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s (panicBytes arithmeticCode) := by
  have open' : pausedOf (stringAllocation notOwner (freePtr s) s) = Word.zero := open_
  have over' : ¬ AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := over
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, owner, open', over']

/-- By the owner, not paused, with the recipient's addition fitting, a supply that would overflow
reverts with the arithmetic panic. -/
theorem mint_supplyOverflow (to amount : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) (open_ : pausedOf s = Word.zero) (bal : AddFits (balanceOf s to) amount)
    (over : ¬ AddFits (supplyOf s) amount) [FreeMemory s 128] :
    Reverts p (Mint.body p) [] [addressValue to, uintValue amount] s (panicBytes arithmeticCode) := by
  have open' : pausedOf (stringAllocation notOwner (freePtr s) s) = Word.zero := open_
  have bal' : AddFits (balanceOf (stringAllocation notOwner (freePtr s) s) to) amount := bal
  have over' : ¬ AddFits (supplyOf (stringAllocation notOwner (freePtr s) s)) amount := over
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Mint [guardedResult, guardedState, AddressClean, clean, owner, open', bal', over']

/-- Not paused, with the sender's balance and the supply covering the amount and the new supply
within the cap: the balance and the supply are lowered. -/
theorem burn_returns (amount : Word) (s : Evm.State) (open_ : pausedOf s = Word.zero)
    (bal : SubFits (balanceOf s (Evm.caller s)) amount) (fits : SubFits (supplyOf s) amount)
    (capSender : balanceSlot (Evm.caller s) ≠ cappedSlot) (within : (supplyOf s).sub amount ≤ capOf s)
    [FreeMemory s 192] :
    Returns p (Burn.body p) [] [uintValue amount] s .unit (afterBurn s (Evm.caller s) amount) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Burn [open_, bal, fits, capSender, within]

/-- Not paused, a sender's balance below the amount reverts `burn` with "insufficient balance"'s
bytes. -/
theorem burn_low (amount : Word) (s : Evm.State) (open_ : pausedOf s = Word.zero)
    (low : balanceOf s (Evm.caller s) < amount) [FreeMemory s 128] :
    Reverts p (Burn.body p) [] [uintValue amount] s insufficient := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  solcore_run Burn [open_, lacks]

/-- The owner pauses: the flag's word is written 1. -/
theorem pause_owner (s : Evm.State) (clean : AddressClean (ownerOf s)) (owner : Evm.caller s = ownerOf s)
    [FreeMemory s 64] :
    Returns p (Pause.body p) [] [] s .unit (flagWritten s true) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Pause [flagWritten, guardedResult, guardedState, AddressClean, clean, owner]

theorem pause_other (s : Evm.State) (clean : AddressClean (ownerOf s)) (other : Evm.caller s ≠ ownerOf s)
    [FreeMemory s 64] :
    Reverts p (Pause.body p) [] [] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run Pause [guardedResult, guardedState, AddressClean, clean, other]

/-- The owner unpauses: the flag's word is written 0. -/
theorem unpause_owner (s : Evm.State) (clean : AddressClean (ownerOf s)) (owner : Evm.caller s = ownerOf s)
    [FreeMemory s 64] :
    Returns p (Unpause.body p) [] [] s .unit (flagWritten s false) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run Unpause [flagWritten, guardedResult, guardedState, AddressClean, clean, owner]

theorem unpause_other (s : Evm.State) (clean : AddressClean (ownerOf s)) (other : Evm.caller s ≠ ownerOf s)
    [FreeMemory s 64] :
    Reverts p (Unpause.body p) [] [] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [ownerOf] at clean other
  solcore_run Unpause [guardedResult, guardedState, AddressClean, clean, other]

/-- The owner hands the contract over: the owner word is written. -/
theorem transferOwnership_owner (to : Word) (s : Evm.State) (clean : AddressClean (ownerOf s))
    (owner : Evm.caller s = ownerOf s) [FreeMemory s 64] :
    Returns p (TransferOwnership.body p) [] [addressValue to] s .unit (ownerWritten s to) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean owner
  solcore_run TransferOwnership [ownerWritten, guardedResult, guardedState, AddressClean, clean, owner]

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

/-- `paused()` returns the stored flag: `false` for a zero word, `true` for any other. -/
theorem paused_returns (s : Evm.State) :
    Returns p (PausedM.body p) [] [] s (.bool (decide (pausedOf s ≠ Word.zero))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run PausedM [pausedOf]

/-- `owner()` returns the stored owner, a clean address word. -/
theorem owner_returns (s : Evm.State) (clean : AddressClean (ownerOf s)) :
    Returns p (OwnerM.body p) [] [] s (addressValue (ownerOf s)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [ownerOf] at clean
  solcore_run OwnerM [ownerOf, guardedResult, guardedState, AddressClean, clean]


end

/-- The cap holds on mint: after `mint_owner`'s run, the stored supply is within the stored cap. -/
theorem mint_owner_within_cap (to amount : Word) (s : Evm.State) (capTo : balanceSlot to ≠ cappedSlot)
    (within : (supplyOf s).add amount ≤ capOf s) :
    supplyOf (afterOwnerMint s to amount) ≤ capOf (afterOwnerMint s to amount) := by
  have distinct : cappedSlot ≠ balanceSlot to := Ne.symm capTo
  have apart : cappedSlot ≠ supplySlot := by decide
  simp only [afterOwnerMint, supplyOf, capOf, storage_stringAllocation, storage_same,
    storage_other _ _ _ _ distinct, storage_other _ _ _ _ apart, storage_hashMemory] at within ⊢
  exact within

#print axioms ownerOf_law
#print axioms requireOwner_owner
#print axioms requireOwner_other
#print axioms transferred_owner
#print axioms transferred_other
#print axioms pauseState_law
#print axioms isPaused_law
#print axioms requireNotPaused_open
#print axioms requireNotPaused_paused
#print axioms requireWithinCap_within
#print axioms requireWithinCap_over
#print axioms debit_law
#print axioms debit_low
#print axioms apply_mint
#print axioms apply_mint_balanceOverflow
#print axioms apply_mint_supplyOverflow
#print axioms apply_transfer
#print axioms apply_transfer_low
#print axioms apply_transfer_overflow
#print axioms apply_burn
#print axioms apply_burn_low
#print axioms update_transfer
#print axioms update_mint
#print axioms update_paused
#print axioms update_transfer_low
#print axioms update_transfer_overflow
#print axioms update_mint_over
#print axioms update_mint_balanceOverflow
#print axioms update_mint_supplyOverflow
#print axioms update_burn
#print axioms update_burn_low
#print axioms transfer_returns
#print axioms transfer_paused
#print axioms transfer_low
#print axioms transfer_overflow
#print axioms mint_owner
#print axioms mint_capExceeded
#print axioms mint_other
#print axioms mint_paused
#print axioms mint_balanceOverflow
#print axioms mint_supplyOverflow
#print axioms burn_returns
#print axioms burn_low
#print axioms pause_owner
#print axioms pause_other
#print axioms unpause_owner
#print axioms unpause_other
#print axioms transferOwnership_owner
#print axioms transferOwnership_other
#print axioms balanceOf_returns
#print axioms totalSupply_returns
#print axioms paused_returns
#print axioms owner_returns
#print axioms mint_owner_within_cap

end Solcore.Prove.ExtensionsTest.Token
