import Solcore.Evm.Basic
import Solcore.Abi.Keccak256
import Solcore.ContractRuntime.Internal.ScalarLaws

/-! Byte-addressed EVM memory. These helpers describe the contents. The opcodes
check address ranges and account for active memory separately. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)
open Solcore.ContractRuntime (encodeWordBytesBE decodeWordBytesBE?)

def wordBytes (value : Word) : Bytes :=
  (encodeWordBytesBE value).data.toList

/-- Decode an exact 32-byte big-endian word. Other lengths give zero.
Opcodes that require right padding read the full 32-byte slice first. -/
def wordOfBytes (bytes : Bytes) : Word :=
  (decodeWordBytesBE? ⟨bytes.toArray⟩).getD Word.zero

@[simp] theorem wordBytes_length (value : Word) : (wordBytes value).length = 32 := by
  exact Solcore.ContractRuntime.encodeWordBytesBE_size value

@[simp] theorem wordOfBytes_wordBytes (value : Word) : wordOfBytes (wordBytes value) = value := by
  change (decodeWordBytesBE? (encodeWordBytesBE value)).getD Word.zero = value
  simp

def readBytes (memory : Nat → Byte) (offset size : Nat) : Bytes :=
  (List.range size).map fun i => memory (offset + i)

def writeBytes (memory : Nat → Byte) (offset : Nat) (bytes : Bytes) : Nat → Byte :=
  fun i =>
    if h : offset ≤ i ∧ i < offset + bytes.length then bytes[i - offset]'(by omega)
    else memory i

def readWord (memory : Nat → Byte) (offset : Nat) : Word :=
  wordOfBytes (readBytes memory offset 32)

def writeWord (memory : Nat → Byte) (offset : Nat) (value : Word) : Nat → Byte :=
  writeBytes memory offset (wordBytes value)

@[simp] theorem readBytes_length (memory : Nat → Byte) (offset size : Nat) :
    (readBytes memory offset size).length = size := by simp [readBytes]

@[simp] theorem readBytes_zero (memory : Nat → Byte) (offset : Nat) :
    readBytes memory offset 0 = [] := rfl

@[simp] theorem writeBytes_nil (memory : Nat → Byte) (offset : Nat) :
    writeBytes memory offset [] = memory := by
  funext i
  simp [writeBytes, show ¬ (offset ≤ i ∧ i < offset) by omega]

@[simp] theorem readBytes_writeBytes (memory : Nat → Byte) (offset : Nat) (bytes : Bytes) :
    readBytes (writeBytes memory offset bytes) offset bytes.length = bytes := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [readBytes, writeBytes, hi]

theorem readBytes_writeBytes_disjoint (memory : Nat → Byte) (src size dst : Nat) (bytes : Bytes)
    (disjoint : src + size ≤ dst ∨ dst + bytes.length ≤ src) :
    readBytes (writeBytes memory dst bytes) src size = readBytes memory src size := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have inside : i < size := by simpa using hi
    simp [readBytes, writeBytes, show ¬ (dst ≤ src + i ∧ src + i < dst + bytes.length) by omega]

@[simp] theorem readWord_writeWord (memory : Nat → Byte) (offset : Nat) (value : Word) :
    readWord (writeWord memory offset value) offset = value := by
  unfold readWord writeWord
  rw [← wordBytes_length value, readBytes_writeBytes, wordOfBytes_wordBytes]

theorem readWord_writeBytes_disjoint (memory : Nat → Byte) (src dst : Nat) (bytes : Bytes)
    (disjoint : src + 32 ≤ dst ∨ dst + bytes.length ≤ src) :
    readWord (writeBytes memory dst bytes) src = readWord memory src := by
  simp only [readWord, readBytes_writeBytes_disjoint memory src 32 dst bytes disjoint]

theorem readBytes_writeWord_disjoint (memory : Nat → Byte) (src size dst : Nat) (value : Word)
    (disjoint : src + size ≤ dst ∨ dst + 32 ≤ src) :
    readBytes (writeWord memory dst value) src size = readBytes memory src size :=
  readBytes_writeBytes_disjoint _ _ _ _ _ (by simpa using disjoint)

theorem readWord_writeWord_disjoint (memory : Nat → Byte) (src dst : Nat) (value : Word)
    (disjoint : src + 32 ≤ dst ∨ dst + 32 ≤ src) :
    readWord (writeWord memory dst value) src = readWord memory src :=
  readWord_writeBytes_disjoint _ _ _ _ (by simpa using disjoint)

def hashBytes (bytes : Bytes) : Word :=
  wordOfBytes (Abi.V1.Keccak256.hash ⟨bytes.toArray⟩).data.toList

/-- Empty ranges have no memory cost, even at the largest offset. -/
def rangeEnd (offset size : Nat) : Nat := if size = 0 then 0 else offset + size

@[simp] def expandedSize (old extent : Nat) : Nat := max old ((extent + 31) / 32 * 32)

/-- Check the exclusive end in Nat before using the memory or committing any
state change. A zero-length slice is valid at any offset. -/
def withMemory (offset size : Nat) (s : State) (k : State → Result) : Result :=
  if size = 0 then k s
  else if offset + size ≤ wordModulus then
    k { s with memorySize := expandedSize s.memorySize (offset + size) }
  else .halt .invalid s

end Solcore.Evm
