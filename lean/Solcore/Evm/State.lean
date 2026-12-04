import Solcore.Core.Primitive

/-!
# The EVM state of source-level assembly

The state that an assembly block reads and writes while one account's code runs. The source
semantics carries it beside its cells, the opcodes of `Solcore.Evm` are functions on it, and a
theorem about a contract's function speaks of it.

It is the state of one call frame. Other accounts appear as far as an opcode reads them, by
balance, nonce and code. A call into another account and a creation are not described here,
and neither is gas.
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

/-- An account as another account's code reads it. -/
structure Account where
  balance : Word := Word.zero
  nonce : Word := Word.zero
  code : Bytes := []
  deriving Repr, BEq, DecidableEq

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

/-- The state of one call frame. `storage` and `transient` are the running account's.
`memory` is by byte offset and `memorySize` is what `msize` reads, in bytes. -/
structure State where
  storage : Word → Word := fun _ => Word.zero
  transient : Word → Word := fun _ => Word.zero
  memory : Nat → Byte := fun _ => 0
  memorySize : Nat := 0
  returndata : Bytes := []
  logs : List Log := []
  accounts : Word → Account := fun _ => {}
  call : Call := {}
  block : Block := {}

instance : Inhabited Block := ⟨{}⟩

instance : Inhabited State := ⟨{}⟩

/-- A state's functions are not printed. -/
instance : Repr State where
  reprPrec state _ :=
    "Evm.State (memorySize := " ++ repr state.memorySize ++ ", logs := " ++ repr state.logs
      ++ ", call := " ++ repr state.call ++ ")"

/-- How an opcode ends the frame: `stop`, `return`, `revert` and `invalid`. -/
inductive Halt where
  | stop
  | output (data : Bytes)
  | revert (data : Bytes)
  | invalid
  deriving Repr, BEq, DecidableEq

end Solcore.Evm
