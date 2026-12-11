import StdProofs.Opcodes

/-! The memory copies of `std.opcodes`: `calldatacopy`, `codecopy`, `extcodecopy` and
`returndatacopy` write a zero-padded slice of their source, `mcopy` the bytes memory held before
it wrote, and `mstore8` one byte. Each grows active memory over its range, and halts with
`invalid` when the range passes addressable memory; `returndatacopy` also halts when it reads past
the return data. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.calldatacopy.definition as OpCalldatacopy
solcore_prepare Sol.Std.opcodes.codecopy.definition as OpCodecopy
solcore_prepare Sol.Std.opcodes.extcodecopy.definition as OpExtcodecopy
solcore_prepare Sol.Std.opcodes.returndatacopy.definition as OpReturndatacopy
solcore_prepare Sol.Std.opcodes.mcopy.definition as OpMcopy
solcore_prepare Sol.Std.opcodes.mstore8.definition as OpMstore8

/-- `size` bytes of `data` from `src`, zero past its end: what CALLDATACOPY, CODECOPY,
EXTCODECOPY and RETURNDATACOPY copy. -/
def copySlice (data : Evm.Bytes) (src size : Nat) : Evm.Bytes :=
  ((data.drop src).take size).rightpad size 0

/-- `bytes` written at `dst`, active memory grown to cover `extent`. -/
def memoryWritten (s : Evm.State) (dst extent : Nat) (bytes : Evm.Bytes) : Evm.State :=
  { s with memory := Evm.writeBytes s.memory dst bytes, memorySize := Evm.expandedSize s.memorySize extent }

/-- The byte `v mod 256` stored at `o`, active memory grown over it. -/
def byteStored (s : Evm.State) (o : Nat) (v : Word) : Evm.State :=
  { s with memory := Evm.update s.memory o (UInt8.ofNat v.val), memorySize := Evm.expandedSize s.memorySize (o + 1) }

theorem copy_written (data : Evm.Bytes) (dst src size : Word) (s : Evm.State)
    (fits : dst.val + size.val ≤ wordModulus) :
    Evm.withMemory dst.val size.val s (fun t =>
      .next none { t with memory := Evm.writeBytes t.memory dst.val (copySlice data src.val size.val) }) =
    .next none (memoryWritten s dst.val (Evm.rangeEnd dst.val size.val) (copySlice data src.val size.val)) := by
  by_cases z : size.val = 0
  · simp [Evm.withMemory, z, memoryWritten, copySlice, Evm.rangeEnd, List.rightpad]
  · simp [Evm.withMemory, z, fits, memoryWritten, Evm.rangeEnd]

theorem copy_outside (data : Evm.Bytes) (dst src size : Word) (s : Evm.State)
    (outside : ¬ dst.val + size.val ≤ wordModulus) :
    Evm.withMemory dst.val size.val s (fun t =>
      .next none { t with memory := Evm.writeBytes t.memory dst.val (copySlice data src.val size.val) }) =
    .halt .invalid s := by
  have nz : size.val ≠ 0 := by have := dst.isLt; omega
  simp [Evm.withMemory, nz, outside]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem calldatacopy_op (a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCalldatacopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.calldata b.val c.val)) := by
  have step : Evm.calldatacopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.calldata b.val c.val)) :=
    copy_written h.evm.call.calldata a b c h.evm fits
  solcore_opcode OpCalldatacopy at 0 [step]

@[solcore_law] theorem calldatacopy_invalid (a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCalldatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.calldatacopy a b c h.evm = .halt .invalid h.evm :=
    copy_outside h.evm.call.calldata a b c h.evm outside
  solcore_opcode OpCalldatacopy at 0 [step]

@[solcore_law] theorem codecopy_op (a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCodecopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.code b.val c.val)) := by
  have step : Evm.codecopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.code b.val c.val)) :=
    copy_written h.evm.call.code a b c h.evm fits
  solcore_opcode OpCodecopy at 0 [step]

@[solcore_law] theorem codecopy_invalid (a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCodecopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.codecopy a b c h.evm = .halt .invalid h.evm :=
    copy_outside h.evm.call.code a b c h.evm outside
  solcore_opcode OpCodecopy at 0 [step]

@[solcore_law] theorem extcodecopy_op (t a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpExtcodecopy.instantiation [] [.word t, .word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val)
        (copySlice (h.evm.accounts (Evm.address160 t)).code b.val c.val)) := by
  have step : Evm.extcodecopy t a b c h.evm = .next none (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val)
      (copySlice (h.evm.accounts (Evm.address160 t)).code b.val c.val)) :=
    copy_written (h.evm.accounts (Evm.address160 t)).code a b c h.evm fits
  solcore_opcode OpExtcodecopy at 0 [step]

@[solcore_law] theorem extcodecopy_invalid (t a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpExtcodecopy.instantiation [] [.word t, .word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.extcodecopy t a b c h.evm = .halt .invalid h.evm :=
    copy_outside (h.evm.accounts (Evm.address160 t)).code a b c h.evm outside
  solcore_opcode OpExtcodecopy at 0 [step]

@[solcore_law] theorem returndatacopy_op (a b c : Word) (h : Heap)
    (inside : b.val + c.val ≤ h.evm.returndata.length) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.returndata b.val c.val)) := by
  have step : Evm.returndatacopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.returndata b.val c.val)) := by
    rw [Evm.returndatacopy, if_pos inside]
    exact copy_written h.evm.returndata a b c h.evm fits
  solcore_opcode OpReturndatacopy at 0 [step]

/-- Reading past the return data halts, as does a destination range past memory. -/
@[solcore_law] theorem returndatacopy_past (a b c : Word) (h : Heap)
    (past : ¬ b.val + c.val ≤ h.evm.returndata.length) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.returndatacopy a b c h.evm = .halt .invalid h.evm := by
    rw [Evm.returndatacopy, if_neg past]
  solcore_opcode OpReturndatacopy at 0 [step]

@[solcore_law] theorem returndatacopy_invalid (a b c : Word) (h : Heap)
    (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.returndatacopy a b c h.evm = .halt .invalid h.evm := by
    rw [Evm.returndatacopy]
    split
    · exact copy_outside h.evm.returndata a b c h.evm outside
    · rfl
  solcore_opcode OpReturndatacopy at 0 [step]

/-- MCOPY reads its source before it writes, so an overlapping copy copies the old bytes. -/
@[solcore_law] theorem mcopy_op (a b c : Word) (h : Heap) (fits : max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpMcopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd (max a.val b.val) c.val) (Evm.readBytes h.evm.memory b.val c.val)) := by
  have step : Evm.mcopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd (max a.val b.val) c.val) (Evm.readBytes h.evm.memory b.val c.val)) := by
    by_cases z : c.val = 0
    · simp [Evm.mcopy, Evm.withMemory, z, memoryWritten, Evm.rangeEnd]
    · simp [Evm.mcopy, Evm.withMemory, z, fits, memoryWritten, Evm.rangeEnd]
  solcore_opcode OpMcopy at 0 [step]

@[solcore_law] theorem mcopy_invalid (a b c : Word) (h : Heap) (outside : ¬ max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpMcopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mcopy a b c h.evm = .halt .invalid h.evm := by
    have nz : c.val ≠ 0 := by have := a.isLt; have := b.isLt; omega
    simp [Evm.mcopy, Evm.withMemory, nz, outside]
  solcore_opcode OpMcopy at 0 [step]

@[solcore_law] theorem mstore8_op (o v : Word) (h : Heap) (fits : o.val + 1 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore8.instantiation [] [.word o, .word v]) h (.ok .unit)
      (byteStored h.evm o.val v) := by
  have step : Evm.mstore8 o v h.evm = .next none (byteStored h.evm o.val v) := by
    simp [Evm.mstore8, Evm.withMemory, fits, byteStored]
  solcore_opcode OpMstore8 at 0 [step]

@[solcore_law] theorem mstore8_invalid (o v : Word) (h : Heap) (outside : ¬ o.val + 1 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore8.instantiation [] [.word o, .word v]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mstore8 o v h.evm = .halt .invalid h.evm := by
    simp [Evm.mstore8, Evm.withMemory, outside]
  solcore_opcode OpMstore8 at 0 [step]
end

end Solcore.Prove.StdLaws
