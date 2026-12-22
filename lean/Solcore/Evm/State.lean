import Solcore.Core.Primitive
import Solcore.Evm.ObjectView

/-!
# The EVM state of source-level assembly

The state that an assembly block reads and writes while one account's code runs. The source
semantics carries it beside its cells, the opcodes of `Solcore.Evm` are functions on it, and a
theorem about a contract's function speaks of it.

A child starts with fresh memory and return data. The outside describes its outcome from
the child context and shared world, indexed by the number of previous questions.
-/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word)

abbrev Byte := UInt8

abbrev Bytes := List Byte

/-- `function` changed at `key`. -/
def update {α β : Type} [DecidableEq α] (function : α → β) (key : α) (value : β) : α → β :=
  fun other => if other = key then value else function other

@[simp] theorem update_same {α β : Type} [DecidableEq α]
    (function : α → β) (key : α) (value : β) :
    update function key value key = value := by
  simp [update]

@[simp] theorem update_other {α β : Type} [DecidableEq α]
    (function : α → β) {key other : α} (value : β) (different : other ≠ key) :
    update function key value other = function other := by
  simp [update, different]

/-- One record of `log0` to `log4`, of the running account. -/
structure Log where
  topics : List Word
  data : Bytes
  deriving Repr, BEq, DecidableEq

/-- Transaction-local lifecycle flags are retained until transaction finalization. -/
structure AccountInfo where
  nonce : Word := Word.zero
  code : Bytes := []
  createdThisTransaction : Bool := false
  pendingDeletion : Bool := false
  deriving Repr, BEq, DecidableEq

structure Account extends AccountInfo where
  balance : Word := Word.zero
  deriving Repr, BEq, DecidableEq

def address160 (value : Word) : Word := Word.ofNatModulo (value.val % 2 ^ 160)

/-- What the running frame was called with. No opcode changes it. -/
structure Call where
  /-- The running account. -/
  address : Word := Word.zero
  caller : Word := Word.zero
  callvalue : Word := Word.zero
  calldata : Bytes := []
  origin : Word := Word.zero
  gasprice : Word := Word.zero
  /-- The running code: the account's, or the creation's while it is being made. -/
  code : Bytes := []
  /-- The outermost call has depth zero. -/
  depth : Nat := 0
  deriving Repr, BEq, DecidableEq

/-- The block of the transaction. No opcode changes it. -/
structure Block where
  coinbase : Word := Word.zero
  timestamp : Word := Word.zero
  number : Word := Word.zero
  prevrandao : Word := Word.zero
  gaslimit : Word := Word.zero
  chainid : Word := Word.zero
  basefee : Word := Word.zero
  blobbasefee : Word := Word.zero
  blockhash : Word → Word := fun _ => Word.zero
  blobhash : Word → Word := fun _ => Word.zero

structure Slots where
  storage : Word → Word := fun _ => Word.zero
  transient : Word → Word := fun _ => Word.zero

abbrev Accounts := Word → Account

structure World where
  accounts : Accounts
  slots : Word → Slots
  logs : List Log

/-- Both kinds of child start with empty memory and empty return data. -/
structure Child where
  world : World
  call : Call
  block : Block
  readOnly : Bool

inductive CallKind where
  | call | callcode | delegatecall | staticcall
  deriving Repr, DecidableEq

structure CallQuestion where
  kind : CallKind
  gas : Word
  /-- Code address, which can differ from the child's execution address. -/
  target : Word
  child : Child

structure CreateQuestion where
  /-- None for CREATE, the supplied salt for CREATE2. -/
  salt : Option Word
  child : Child

/-- Separate balance and lifecycle operations keep metadata writes from
overwriting the balance established at child entry. -/
inductive AccountEffect where
  | transfer (sender recipient amount : Word)
  | destroy (account beneficiary : Word)
  | setInfo (address : Word) (info : AccountInfo)

structure Effects where
  /-- Final slots of changed accounts, including reentrant changes to the parent. -/
  slots : Word → Option Slots := fun _ => none
  accounts : List AccountEffect := []
  logs : List Log := []

inductive Answer where
  | failure (data : Bytes)
  /-- Call return bytes, or the runtime code produced by successful init code. -/
  | success (data : Bytes) (effects : Effects)

structure Outside where
  cursor : Nat := 0
  /-- The backend's start of free memory for this frame. -/
  memoryGuard : Word := Word.zero
  msizeAt : Nat → Word := fun _ => Word.zero
  gasAt : Nat → Word := fun _ => Word.zero
  callAt : Nat → CallQuestion → Answer := fun _ _ => .failure []
  createAt : Nat → CreateQuestion → Answer := fun _ _ => .failure []

def Outside.advance (o : Outside) : Outside := { o with cursor := o.cursor + 1 }

@[simp] theorem Outside.advance_cursor (o : Outside) : o.advance.cursor = o.cursor + 1 := rfl

/-- The state of one call frame. `storage` and `transient` are the running account's.
`memory` is by byte offset. `memorySize` tracks the extent of the model's memory accesses
in bytes. The backend supplies `msize` through `outside`. -/
structure State where
  storage : Word → Word := fun _ => Word.zero
  transient : Word → Word := fun _ => Word.zero
  memory : Nat → Byte := fun _ => 0
  memorySize : Nat := 0
  returndata : Bytes := []
  logs : List Log := []
  accounts : Accounts := fun _ => {}
  call : Call := {}
  block : Block := {}
  /-- Slots of addresses other than the executing account. -/
  otherSlots : Word → Slots := fun _ => {}
  outside : Outside := {}
  /-- The linked artifact of the running code, which only the object builtins read. A frame
  has none unless its runner attaches one, and no opcode changes it. -/
  objectView? : Option ObjectView := none

instance : Inhabited Block := ⟨{}⟩

instance : Inhabited State := ⟨{}⟩

/-- A state's functions are not printed. -/
instance : Repr State where
  reprPrec state _ :=
    "Evm.State (memorySize := " ++ repr state.memorySize ++ ", logs := " ++ repr state.logs
      ++ ", call := " ++ repr state.call ++ ")"

/-- How an opcode ends the frame. -/
inductive Halt where
  | stop
  | output (data : Bytes)
  | revert (data : Bytes)
  | invalid
  | selfdestruct (beneficiary : Word)
  deriving Repr, BEq, DecidableEq

end Solcore.Evm
