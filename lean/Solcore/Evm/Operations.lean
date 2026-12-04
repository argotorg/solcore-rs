import Solcore.Evm.Basic
import Solcore.Evm.Memory
import Solcore.Abi.Keccak256

/-! Named opcode meanings. Total reads return a word and total writes return the
updated state. Operations that can halt or be refused return a `Result`. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)

private def flag (b : Bool) : Word := if b then Word.ofNatModulo 1 else Word.zero

def add (left right : Word) (_ : State) : Word := Word.add left right

def addmod (left right modulus : Word) (_ : State) : Word := Word.addMod left right modulus

def and (left right : Word) (_ : State) : Word := Word.bitAnd left right

def byte (index value : Word) (_ : State) : Word := Word.byteAt index value

def clz (value : Word) (_ : State) : Word := Word.clz value

def div (left right : Word) (_ : State) : Word := Word.udiv left right

def eq (left right : Word) (_ : State) : Word := flag (left == right)

def exp (base exponent : Word) (_ : State) : Word := Word.pow base exponent

def gt (left right : Word) (_ : State) : Word := flag (left > right)

def iszero (value : Word) (_ : State) : Word := flag (value == Word.zero)

def lt (left right : Word) (_ : State) : Word := flag (left < right)

def mod (left right : Word) (_ : State) : Word := Word.umod left right

def mul (left right : Word) (_ : State) : Word := Word.mul left right

def mulmod (left right modulus : Word) (_ : State) : Word := Word.mulMod left right modulus

def not (value : Word) (_ : State) : Word := Word.bitNot value

def or (left right : Word) (_ : State) : Word := Word.bitOr left right

def sar (distance value : Word) (_ : State) : Word := value.shiftArithmeticRight distance

def sdiv (left right : Word) (_ : State) : Word := Word.sdiv left right

def sgt (left right : Word) (_ : State) : Word := flag (left.signedGt right)

def shl (distance value : Word) (_ : State) : Word := value.shiftLeft distance

def shr (distance value : Word) (_ : State) : Word := value.shiftRight distance

def signextend (index value : Word) (_ : State) : Word := Word.signExtend index value

def slt (left right : Word) (_ : State) : Word := flag (right.signedGt left)

def smod (left right : Word) (_ : State) : Word := Word.smod left right

def sub (left right : Word) (_ : State) : Word := Word.sub left right

def xor (left right : Word) (_ : State) : Word := Word.bitXor left right

def pop (_ : Word) (s : State) : State := s

def memoryguard (value : Word) (_ : State) : Word := value

/-- Addresses used both as account keys and as opcode results are 160 bits. -/
def address160 (value : Word) : Word := Word.ofNatModulo (value.val % 2 ^ 160)

def balance (target : Word) (s : State) : Word := (s.accounts (address160 target)).balance

def address (s : State) : Word := address160 s.call.address

def caller (s : State) : Word := address160 s.call.caller

def origin (s : State) : Word := address160 s.call.origin

def coinbase (s : State) : Word := address160 s.block.coinbase

def selfbalance (s : State) : Word := balance s.call.address s

def msize (s : State) : Word := Word.ofNatModulo s.memorySize

def codesize (s : State) : Word := Word.ofNatModulo s.call.code.length

def calldatasize (s : State) : Word := Word.ofNatModulo s.call.calldata.length

def returndatasize (s : State) : Word := Word.ofNatModulo s.returndata.length

def basefee (s : State) : Word := s.block.basefee

def blobbasefee (s : State) : Word := s.block.blobbasefee

def chainid (s : State) : Word := s.block.chainid

def gaslimit (s : State) : Word := s.block.gaslimit

def number (s : State) : Word := s.block.number

def prevrandao (s : State) : Word := s.block.prevrandao

def timestamp (s : State) : Word := s.block.timestamp

def callvalue (s : State) : Word := s.call.callvalue

def gasprice (s : State) : Word := s.call.gasprice

def blobhash (index : Word) (s : State) : Word := s.block.blobhash index

def blockhash (index : Word) (s : State) : Word :=
  if index < s.block.number ∧ s.block.number.val ≤ index.val + 256 then s.block.blockhash index
  else Word.zero

def extcodesize (target : Word) (s : State) : Word :=
  Word.ofNatModulo (s.accounts (address160 target)).code.length

def hashBytes (bytes : Bytes) : Word :=
  wordOfBytes (Abi.V1.Keccak256.hash ⟨bytes.toArray⟩).data.toList

def extcodehash (target : Word) (s : State) : Word :=
  let account := s.accounts (address160 target)
  if account.balance = Word.zero ∧ account.nonce = Word.zero ∧ account.code = [] then Word.zero
  else hashBytes account.code

private def paddedSlice (bytes : Bytes) (offset size : Nat) : Bytes :=
  ((bytes.drop offset).take size).rightpad size 0

def calldataload (offset : Word) (s : State) : Word :=
  wordOfBytes (paddedSlice s.call.calldata offset.val 32)

def sload (key : Word) (s : State) : Word := s.storage key

def sstore (key value : Word) (s : State) : State :=
  { s with storage := update s.storage key value }

def tload (key : Word) (s : State) : Word := s.transient key

def tstore (key value : Word) (s : State) : State :=
  { s with transient := update s.transient key value }

@[simp] theorem sload_sstore_same (key value : Word) (s : State) :
    sload key (sstore key value s) = value := update_same _ _ _

@[simp] theorem sload_sstore_other (key other value : Word) (s : State) (h : other ≠ key) :
    sload other (sstore key value s) = sload other s := update_other _ _ h

@[simp] theorem tload_tstore_same (key value : Word) (s : State) :
    tload key (tstore key value s) = value := update_same _ _ _

@[simp] theorem tload_tstore_other (key other value : Word) (s : State) (h : other ≠ key) :
    tload other (tstore key value s) = tload other s := update_other _ _ h

/-- Check the exclusive end in Nat before using the memory or committing any
state change. A zero-length slice is valid at any offset. -/
def withMemory (offset size : Nat) (s : State) (k : State → Result) : Result :=
  if size = 0 then k s
  else if offset + size ≤ wordModulus then
    k { s with memorySize := max s.memorySize ((offset + size + 31) / 32 * 32) }
  else .halt .invalid s

def mload (offset : Word) (s : State) : Result :=
  withMemory offset.val 32 s fun t => .next (some (readWord t.memory offset.val)) t

def mstore (offset value : Word) (s : State) : Result :=
  withMemory offset.val 32 s fun t =>
    .next none { t with memory := writeWord t.memory offset.val value }

def mstore8 (offset value : Word) (s : State) : Result :=
  withMemory offset.val 1 s fun t =>
    .next none { t with memory := update t.memory offset.val (UInt8.ofNat value.val) }

/-- The maximum offset suffices to check and expand both equal-length ranges.
Read from the original memory so overlapping copies use a snapshot. -/
def mcopy (dst src size : Word) (s : State) : Result :=
  withMemory (max dst.val src.val) size.val s fun t =>
    let bytes := readBytes s.memory src.val size.val
    .next none { t with memory := writeBytes t.memory dst.val bytes }

private def copyFrom (data : Bytes) (dst src size : Word) (s : State) : Result :=
  withMemory dst.val size.val s fun t =>
    let bytes := paddedSlice data src.val size.val
    .next none { t with memory := writeBytes t.memory dst.val bytes }

def calldatacopy (dst src size : Word) (s : State) : Result :=
  copyFrom s.call.calldata dst src size s

def codecopy (dst src size : Word) (s : State) : Result :=
  copyFrom s.call.code dst src size s

def extcodecopy (target dst src size : Word) (s : State) : Result :=
  copyFrom (s.accounts (address160 target)).code dst src size s

def returndatacopy (dst src size : Word) (s : State) : Result :=
  if src.val + size.val ≤ s.returndata.length then copyFrom s.returndata dst src size s
  else .halt .invalid s

def keccak256 (offset size : Word) (s : State) : Result :=
  withMemory offset.val size.val s fun t =>
    .next (some (hashBytes (readBytes t.memory offset.val size.val))) t

private def emitLog (topics : List Word) (offset size : Word) (s : State) : Result :=
  withMemory offset.val size.val s fun t =>
    let entry : Log := ⟨topics, readBytes t.memory offset.val size.val⟩
    .next none { t with logs := t.logs ++ [entry] }

def log0 (offset size : Word) (s : State) : Result :=
  emitLog [] offset size s

def log1 (offset size a : Word) (s : State) : Result :=
  emitLog [a] offset size s

def log2 (offset size a b : Word) (s : State) : Result :=
  emitLog [a, b] offset size s

def log3 (offset size a b c : Word) (s : State) : Result :=
  emitLog [a, b, c] offset size s

def log4 (offset size a b c d : Word) (s : State) : Result :=
  emitLog [a, b, c, d] offset size s

def stop (s : State) : Result := .halt .stop s

def «return» (offset size : Word) (s : State) : Result :=
  withMemory offset.val size.val s fun t => .halt (.output (readBytes t.memory offset.val size.val)) t

def revert (offset size : Word) (s : State) : Result :=
  withMemory offset.val size.val s fun t => .halt (.revert (readBytes t.memory offset.val size.val)) t

def invalid (s : State) : Result := .halt .invalid s

def gas (_ : State) : Result :=
  .refused .gas .gasUnavailable

def call (_gas _target _value _in _inSize _out _outSize : Word) (_ : State) : Result :=
  .refused .call .childCallUnavailable

def callcode (_gas _target _value _in _inSize _out _outSize : Word) (_ : State) : Result :=
  .refused .callcode .childCallUnavailable

def delegatecall (_gas _target _in _inSize _out _outSize : Word) (_ : State) : Result :=
  .refused .delegatecall .childCallUnavailable

def staticcall (_gas _target _in _inSize _out _outSize : Word) (_ : State) : Result :=
  .refused .staticcall .childCallUnavailable

def create (_value _offset _size : Word) (_ : State) : Result :=
  .refused .create .creationUnavailable

def create2 (_value _offset _size _salt : Word) (_ : State) : Result :=
  .refused .create2 .creationUnavailable

def selfdestruct (_beneficiary : Word) (_ : State) : Result :=
  .refused .selfdestruct .accountLifecycleUnavailable

def dataoffset (_object : Word) (_ : State) : Result :=
  .refused .dataoffset .objectLayoutUnavailable

def datasize (_object : Word) (_ : State) : Result :=
  .refused .datasize .objectLayoutUnavailable

end Solcore.Evm
