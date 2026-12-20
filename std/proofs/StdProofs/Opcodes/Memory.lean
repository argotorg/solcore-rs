import StdProofs.Opcodes.Pure

/-! The memory wrappers of `std.opcodes`, by `solcore_opcode`: `mstore` and `mstore8` write,
`keccak256` hashes a range, `log0` to `log4` append a log of a range and `revert_` halts with one.
`calldatacopy`, `codecopy`, `extcodecopy` and `returndatacopy` write a zero-padded slice of their
source, `mcopy` the bytes memory held before it wrote. Each grows active memory over its range, and
halts with `invalid` when the range passes addressable memory; `returndatacopy` also halts when it
reads past the return data. A law whose step the model leaves open (`mstore`, `keccak256`, the
logs, `revert_`) takes that step as its premise. `nextState` is the state a step leaves when it
continues, and `mcopy_next`/`calldatacopy_next` say those two continue within addressable memory.
`mload` and `return_` are prepared here; their laws (`mload_law`, `return_law`) are `MemoryWords`',
stated with its `grow` and `frameOutput`. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.mstore.definition as OpMstore
solcore_prepare Sol.Std.opcodes.keccak256.definition as OpKeccak256
solcore_prepare Sol.Std.opcodes.log0.definition as OpLog0
solcore_prepare Sol.Std.opcodes.log1.definition as OpLog1
solcore_prepare Sol.Std.opcodes.log2.definition as OpLog2
solcore_prepare Sol.Std.opcodes.log3.definition as OpLog3
solcore_prepare Sol.Std.opcodes.log4.definition as OpLog4
solcore_prepare Sol.Std.opcodes.revert_.definition as OpRevert
solcore_prepare Sol.Std.opcodes.calldatacopy.definition as OpCalldatacopy
solcore_prepare Sol.Std.opcodes.codecopy.definition as OpCodecopy
solcore_prepare Sol.Std.opcodes.extcodecopy.definition as OpExtcodecopy
solcore_prepare Sol.Std.opcodes.returndatacopy.definition as OpReturndatacopy
solcore_prepare Sol.Std.opcodes.mcopy.definition as OpMcopy
solcore_prepare Sol.Std.opcodes.mstore8.definition as OpMstore8
solcore_prepare Sol.Std.opcodes.mload.definition as OpMload
solcore_prepare Sol.Std.opcodes.return_.definition as OpReturn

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

namespace OpcodeLaw
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

theorem mstore (o x : Word) (h : Heap) final (step : Evm.mstore o x h.evm = .next none final) :
    CallOutcome (applyFunction p OpMstore.instantiation [] [.word o, .word x]) h (.ok .unit) final := by
  solcore_opcode OpMstore fuel 0 [step]

theorem keccak256 (o n : Word) (h : Heap) hash final (step : Evm.keccak256 o n h.evm = .next (some hash) final) :
    CallOutcome (applyFunction p OpKeccak256.instantiation [] [.word o, .word n]) h (.ok (.word hash)) final := by
  solcore_opcode OpKeccak256 fuel 0 [step]

theorem revertOp (o n : Word) (h : Heap) bytes final (step : Evm.revert o n h.evm = .halt (.revert bytes) final) :
    CallOutcome (applyFunction p OpRevert.instantiation [] [.word o, .word n]) h
      (.error (.fault (.halted (.revert bytes)))) final := by
  solcore_opcode OpRevert fuel 0 [step]

end OpcodeLaw

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem log0_op (o n : Word) (h : Heap) final :
    Evm.log0 o n h.evm = .next none final →
    CallOutcome (applyFunction p OpLog0.instantiation [] [.word o, .word n]) h (.ok .unit) final := by
  intro step
  solcore_opcode OpLog0 fuel 0 [step]

@[solcore_law] theorem log1_op (o n t₁ : Word) (h : Heap) final :
    Evm.log1 o n t₁ h.evm = .next none final →
    CallOutcome (applyFunction p OpLog1.instantiation [] [.word o, .word n, .word t₁]) h
      (.ok .unit) final := by
  intro step
  solcore_opcode OpLog1 fuel 0 [step]

@[solcore_law] theorem log2_op (o n t₁ t₂ : Word) (h : Heap) final :
    Evm.log2 o n t₁ t₂ h.evm = .next none final →
    CallOutcome (applyFunction p OpLog2.instantiation [] [.word o, .word n, .word t₁, .word t₂]) h
      (.ok .unit) final := by
  intro step
  solcore_opcode OpLog2 fuel 0 [step]

@[solcore_law] theorem log3_op (o n t₁ t₂ t₃ : Word) (h : Heap) final :
    Evm.log3 o n t₁ t₂ t₃ h.evm = .next none final →
    CallOutcome (applyFunction p OpLog3.instantiation []
      [.word o, .word n, .word t₁, .word t₂, .word t₃]) h (.ok .unit) final := by
  intro step
  solcore_opcode OpLog3 fuel 0 [step]

@[solcore_law] theorem log4_op (o n t₁ t₂ t₃ t₄ : Word) (h : Heap) final :
    Evm.log4 o n t₁ t₂ t₃ t₄ h.evm = .next none final →
    CallOutcome (applyFunction p OpLog4.instantiation []
      [.word o, .word n, .word t₁, .word t₂, .word t₃, .word t₄]) h (.ok .unit) final := by
  intro step
  solcore_opcode OpLog4 fuel 0 [step]

@[solcore_law] theorem calldatacopy_op (a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCalldatacopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.calldata b.val c.val)) := by
  have step : Evm.calldatacopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.calldata b.val c.val)) :=
    copy_written h.evm.call.calldata a b c h.evm fits
  solcore_opcode OpCalldatacopy fuel 0 [step]

@[solcore_law] theorem calldatacopy_invalid (a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCalldatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.calldatacopy a b c h.evm = .halt .invalid h.evm :=
    copy_outside h.evm.call.calldata a b c h.evm outside
  solcore_opcode OpCalldatacopy fuel 0 [step]

@[solcore_law] theorem codecopy_op (a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCodecopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.code b.val c.val)) := by
  have step : Evm.codecopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.call.code b.val c.val)) :=
    copy_written h.evm.call.code a b c h.evm fits
  solcore_opcode OpCodecopy fuel 0 [step]

@[solcore_law] theorem codecopy_invalid (a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpCodecopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.codecopy a b c h.evm = .halt .invalid h.evm :=
    copy_outside h.evm.call.code a b c h.evm outside
  solcore_opcode OpCodecopy fuel 0 [step]

@[solcore_law] theorem extcodecopy_op (t a b c : Word) (h : Heap) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpExtcodecopy.instantiation [] [.word t, .word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val)
        (copySlice (h.evm.accounts (Evm.address160 t)).code b.val c.val)) := by
  have step : Evm.extcodecopy t a b c h.evm = .next none (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val)
      (copySlice (h.evm.accounts (Evm.address160 t)).code b.val c.val)) :=
    copy_written (h.evm.accounts (Evm.address160 t)).code a b c h.evm fits
  solcore_opcode OpExtcodecopy fuel 0 [step]

@[solcore_law] theorem extcodecopy_invalid (t a b c : Word) (h : Heap) (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpExtcodecopy.instantiation [] [.word t, .word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.extcodecopy t a b c h.evm = .halt .invalid h.evm :=
    copy_outside (h.evm.accounts (Evm.address160 t)).code a b c h.evm outside
  solcore_opcode OpExtcodecopy fuel 0 [step]

@[solcore_law] theorem returndatacopy_op (a b c : Word) (h : Heap)
    (inside : b.val + c.val ≤ h.evm.returndata.length) (fits : a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.returndata b.val c.val)) := by
  have step : Evm.returndatacopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd a.val c.val) (copySlice h.evm.returndata b.val c.val)) := by
    rw [Evm.returndatacopy, ite_eq_left inside]
    exact copy_written h.evm.returndata a b c h.evm fits
  solcore_opcode OpReturndatacopy fuel 0 [step]

/-- Reading past the return data halts, as does a destination range past memory. -/
@[solcore_law] theorem returndatacopy_past (a b c : Word) (h : Heap)
    (past : ¬ b.val + c.val ≤ h.evm.returndata.length) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.returndatacopy a b c h.evm = .halt .invalid h.evm := by
    rw [Evm.returndatacopy, ite_eq_right past]
  solcore_opcode OpReturndatacopy fuel 0 [step]

@[solcore_law] theorem returndatacopy_invalid (a b c : Word) (h : Heap)
    (outside : ¬ a.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpReturndatacopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.returndatacopy a b c h.evm = .halt .invalid h.evm := by
    rw [Evm.returndatacopy]
    split
    · exact copy_outside h.evm.returndata a b c h.evm outside
    · rfl
  solcore_opcode OpReturndatacopy fuel 0 [step]

/-- MCOPY reads its source before it writes, so an overlapping copy copies the old bytes. -/
@[solcore_law] theorem mcopy_op (a b c : Word) (h : Heap) (fits : max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpMcopy.instantiation [] [.word a, .word b, .word c]) h (.ok .unit)
      (memoryWritten h.evm a.val (Evm.rangeEnd (max a.val b.val) c.val) (Evm.readBytes h.evm.memory b.val c.val)) := by
  have step : Evm.mcopy a b c h.evm = .next none
      (memoryWritten h.evm a.val (Evm.rangeEnd (max a.val b.val) c.val) (Evm.readBytes h.evm.memory b.val c.val)) := by
    by_cases z : c.val = 0
    · simp [Evm.mcopy, Evm.withMemory, z, memoryWritten, Evm.rangeEnd]
    · simp [Evm.mcopy, Evm.withMemory, z, fits, memoryWritten, Evm.rangeEnd]
  solcore_opcode OpMcopy fuel 0 [step]

@[solcore_law] theorem mcopy_invalid (a b c : Word) (h : Heap) (outside : ¬ max a.val b.val + c.val ≤ wordModulus) :
    CallOutcome (applyFunction p OpMcopy.instantiation [] [.word a, .word b, .word c]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mcopy a b c h.evm = .halt .invalid h.evm := by
    have nz : c.val ≠ 0 := by have := a.isLt; have := b.isLt; omega
    simp [Evm.mcopy, Evm.withMemory, nz, outside]
  solcore_opcode OpMcopy fuel 0 [step]

@[solcore_law] theorem mstore8_op (o v : Word) (h : Heap) (fits : o.val + 1 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore8.instantiation [] [.word o, .word v]) h (.ok .unit)
      (byteStored h.evm o.val v) := by
  have step : Evm.mstore8 o v h.evm = .next none (byteStored h.evm o.val v) := by
    simp [Evm.mstore8, Evm.withMemory, fits, byteStored]
  solcore_opcode OpMstore8 fuel 0 [step]

@[solcore_law] theorem mstore8_invalid (o v : Word) (h : Heap) (outside : ¬ o.val + 1 ≤ wordModulus) :
    CallOutcome (applyFunction p OpMstore8.instantiation [] [.word o, .word v]) h
      (.error (.fault (.halted .invalid))) h.evm := by
  have step : Evm.mstore8 o v h.evm = .halt .invalid h.evm := by
    simp [Evm.mstore8, Evm.withMemory, outside]
  solcore_opcode OpMstore8 fuel 0 [step]
end

/-- The state an EVM step leaves when it continues, else `s`. -/
def nextState (r : Evm.Result) (s : Evm.State) : Evm.State :=
  match r with
  | .next _ t => t
  | _ => s

theorem withMemory_next {o n : Nat} {s : Evm.State} {k : Evm.State → Evm.Result}
    (fits : o + n ≤ wordModulus) (cont : ∀ t, ∃ u, k t = .next none u) :
    ∃ t, Evm.withMemory o n s k = .next none t := by
  unfold Evm.withMemory
  by_cases z : n = 0
  · rw [ite_eq_left z]; exact cont s
  · rw [ite_eq_right z, ite_eq_left fits]; exact cont _

theorem nextState_of {r : Evm.Result} {s t : Evm.State} (e : r = .next none t) : nextState r s = t := by
  rw [e]; rfl

theorem mcopy_next (a b c : Word) (s : Evm.State) (fits : max a.val b.val + c.val ≤ wordModulus) :
    ∃ t, Evm.mcopy a b c s = .next none t := by
  apply withMemory_next fits; intro _; exact ⟨_, rfl⟩

theorem calldatacopy_next (a b c : Word) (s : Evm.State) (fits : a.val + c.val ≤ wordModulus) :
    ∃ t, Evm.calldatacopy a b c s = .next none t := by
  have e : Evm.calldatacopy a b c s = Evm.withMemory a.val c.val s (fun t =>
      .next none { t with
        memory := (Evm.writeBytes t.memory a.val (((s.call.calldata.drop b.val).take c.val).rightpad c.val 0)) })
      := rfl
  rw [e]; apply withMemory_next fits; intro _; exact ⟨_, rfl⟩

end Solcore.Prove.StdLaws
