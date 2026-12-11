import StdProofs.Calls
import StdProofs.OpcodesMore

/-! std's hashes and modular arithmetic: `keccak256_`, `sha256` and `ripemd160` at the two types
that are both `MemorySize` and `MemoryPointer`, `memory_ref` and `memory<bytes>`; `sha256` and
`ripemd160` STATICCALL precompiles 2 and 3, whose reply is the outside's answer, and read the word
the reply leaves at 0. `addmod` and `mulmod` at `uint256` revert on a zero modulus. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary storageRef wrapped)

set_option quotPrecheck false
local notation "refTy" => TypeSystem.Ty.nominal Sol.Std.std.memory_ref.id []
local notation "sizeRef" => discharge Sol.Std.std.«impl#MemorySize<memory_ref>».signature [] []
local notation "ptrRef" => discharge Sol.Std.std.«impl#MemoryPointer<memory_ref>».signature [] []
local notation "w32" => Word.ofNatModulo 32
local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
local notation "memBytesTy" => TypeSystem.Ty.nominal Sol.Std.std.memory.id [bytesTy]
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy
local notation "sizeMemBytes" => discharge Sol.Std.std.«impl#MemorySize<memory(bytes)>».signature [] []
local notation "ptrMemBytes" => discharge Sol.Std.std.«impl#MemoryPointer<memory(bytes)>».signature [] []

/-- A `memory_ref` over `len` bytes at `ptr`. -/
noncomputable abbrev memoryRefValue (ptr len : Word) : Value :=
  .constructed ⟨⟨Sol.Std.std.memory_ref.id, 0⟩, [], [.word, .word], refTy⟩ [.word ptr, .word len]

solcore_prepare Sol.Std.std.«impl#MemorySize<memory_ref>».len.definition as ORefLen
solcore_prepare Sol.Std.std.«impl#MemoryPointer<memory_ref>».ptr.definition as ORefPtr
solcore_prepare Sol.Std.std.sha256.definition as Sha256Ref at [refTy] with evidenceDictionary [sizeRef, ptrRef]
solcore_prepare Sol.Std.std.ripemd160.definition as Ripemd160Ref at [refTy] with evidenceDictionary [sizeRef, ptrRef]
solcore_prepare Sol.Std.std.keccak256_.definition as KeccakRef at [refTy] with evidenceDictionary [sizeRef, ptrRef]
solcore_prepare Sol.Std.std.sha256.definition as Sha256Bytes at [memBytesTy]
  with evidenceDictionary [sizeMemBytes, ptrMemBytes]
solcore_prepare Sol.Std.std.ripemd160.definition as Ripemd160Bytes at [memBytesTy]
  with evidenceDictionary [sizeMemBytes, ptrMemBytes]
solcore_prepare Sol.Std.std.keccak256_.definition as KeccakBytes at [memBytesTy]
  with evidenceDictionary [sizeMemBytes, ptrMemBytes]
solcore_prepare Sol.Std.std.addmod.definition as StdAddmod
solcore_prepare Sol.Std.std.mulmod.definition as StdMulmod

/-- The STATICCALL a hashing precompile gets: `len` bytes at `ptr` in, 32 bytes at 0 out, with the
outside's gas answer at the cursor. -/
def hashCall (target ptr len : Word) (s : Evm.State) : Evm.CallArgs :=
  ⟨.staticcall, s.outside.gasAt s.outside.cursor, target, Word.zero, ptr, len, Word.zero, w32⟩

/-- The parent after that call, from the state before `gas()`. -/
def hashCalled (target ptr len : Word) (s : Evm.State) : Evm.State :=
  (hashCall target ptr len s).after (advanced s)

/-- What a precompile hash gives: a failed call reverts with `selector`; else the word at 0. -/
noncomputable def hashResult (target selector ptr len : Word) (s : Evm.State) : Except Stop Value :=
  if ((hashCall target ptr len s).reply (advanced s)).word = Word.zero then
    .error (.fault (.halted (.revert (errorBytes selector))))
  else .ok (wrapped Sol.Std.std.bytes32.id (Evm.readWord (hashCalled target ptr len s).memory 0))

def hashState (target selector ptr len : Word) (s : Evm.State) : Evm.State :=
  if ((hashCall target ptr len s).reply (advanced s)).word = Word.zero then
    errorState selector (hashCalled target ptr len s)
  else grow (hashCalled target ptr len s) 32

/-- `SHA256CallFailed()`, `RIPEMD160CallFailed()`. -/
def sha256CallFailed : Word := Word.ofNatModulo 0x68c071bb
def ripemd160CallFailed : Word := Word.ofNatModulo 0x31a72d92

/-- `AddModWithZero()` and `MulModWithZero()`. -/
def addModWithZero : Word := Word.ofNatModulo 0x7125cbb9
def mulModWithZero : Word := Word.ofNatModulo 0xdaea23b9

/-- KECCAK256 over `len` bytes at `ptr`, which fit in memory: the hash of those bytes, active memory
grown over them. -/
theorem keccak_fits (ptr len : Word) (s : Evm.State) (fits : ptr.val + len.val ≤ wordModulus) :
    Evm.keccak256 ptr len s =
      .next (some (Evm.hashBytes (Evm.readBytes s.memory ptr.val len.val))) (grow s (Evm.rangeEnd ptr.val len.val)) := by
  by_cases z : len.val = 0
  · simp [Evm.keccak256, Evm.withMemory, z, grow, Evm.rangeEnd]
  · simp [Evm.keccak256, Evm.withMemory, z, fits, grow, Evm.rangeEnd]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem hashInputLen_law (ptr len : Word) (h : Heap) :
    CallOutcome (invokeBody p (ORefLen.body p) [] [memoryRefValue ptr len]) h (.ok (.word len)) h.evm := by
  solcore_run ORefLen

@[solcore_law] theorem hashInputPtr_law (ptr len : Word) (h : Heap) :
    CallOutcome (invokeBody p (ORefPtr.body p) [] [memoryRefValue ptr len]) h (.ok (.word ptr)) h.evm := by
  solcore_run ORefPtr

@[solcore_law] theorem sha256_ref_law (ptr len : Word) (h : Heap) (fits : ptr.val + len.val ≤ wordModulus) :
    CallOutcome (applyFunction p Sha256Ref.instantiation Sha256Ref.evidence [memoryRefValue ptr len]) h
      (hashResult (Word.ofNatModulo 2) sha256CallFailed ptr len h.evm)
      (hashState (Word.ofNatModulo 2) sha256CallFailed ptr len h.evm) := by
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 2) ptr len Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      have big : 32 < wordModulus := by decide
      split <;> omega)
  by_cases called : ((hashCall (Word.ofNatModulo 2) ptr len h.evm).reply (advanced h.evm)).word = Word.zero
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Sha256Ref [guardedResult, guardedState, called', called, hashResult, hashState, hashCalled, hashCall, sha256CallFailed]
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Sha256Ref [guardedResult, guardedState, called', called, hashResult, hashState, hashCalled, hashCall,
      bytes32_constructed, show (Word.zero : Word).val = 0 from rfl]
@[solcore_law] theorem ripemd160_ref_law (ptr len : Word) (h : Heap) (fits : ptr.val + len.val ≤ wordModulus) :
    CallOutcome (applyFunction p Ripemd160Ref.instantiation Ripemd160Ref.evidence [memoryRefValue ptr len]) h
      (hashResult (Word.ofNatModulo 3) ripemd160CallFailed ptr len h.evm)
      (hashState (Word.ofNatModulo 3) ripemd160CallFailed ptr len h.evm) := by
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 3) ptr len Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl]
      have big : 32 < wordModulus := by decide
      split <;> omega)
  by_cases called : ((hashCall (Word.ofNatModulo 3) ptr len h.evm).reply (advanced h.evm)).word = Word.zero
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Ripemd160Ref [guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, ripemd160CallFailed]
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Ripemd160Ref [guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, bytes32_constructed, show (Word.zero : Word).val = 0 from rfl]

@[solcore_law] theorem keccak_ref_law (ptr len : Word) (h : Heap) (fits : ptr.val + len.val ≤ wordModulus) :
    CallOutcome (applyFunction p KeccakRef.instantiation KeccakRef.evidence [memoryRefValue ptr len]) h
      (.ok (wrapped Sol.Std.std.bytes32.id (Evm.hashBytes (Evm.readBytes h.evm.memory ptr.val len.val))))
      (grow h.evm (Evm.rangeEnd ptr.val len.val)) := by
  have keccak (cells : List Cell) :=
    OpcodeLaw.keccak256 ext ptr len ⟨cells, h.evm⟩ _ _ (keccak_fits ptr len h.evm fits)
  solcore_run KeccakRef [bytes32_constructed]

@[solcore_law] theorem std_addmod_law (x y k : Word) (h : Heap) :
    CallOutcome (applyFunction p StdAddmod.instantiation [] [uintValue x, uintValue y, uintValue k]) h
      (guardedResult (decide (k ≠ Word.zero)) (uintValue (x.addMod y k)) addModWithZero)
      (guardedState (decide (k ≠ Word.zero)) addModWithZero h.evm) := by
  by_cases zero : k = Word.zero
  · solcore_run StdAddmod [uint_constructed, zero, guardedResult, guardedState, addModWithZero]
  · solcore_run StdAddmod [uint_constructed, zero, guardedResult, guardedState]

@[solcore_law] theorem std_mulmod_law (x y k : Word) (h : Heap) :
    CallOutcome (applyFunction p StdMulmod.instantiation [] [uintValue x, uintValue y, uintValue k]) h
      (guardedResult (decide (k ≠ Word.zero)) (uintValue (x.mulMod y k)) mulModWithZero)
      (guardedState (decide (k ≠ Word.zero)) mulModWithZero h.evm) := by
  by_cases zero : k = Word.zero
  · solcore_run StdMulmod [uint_constructed, zero, guardedResult, guardedState, mulModWithZero]
  · solcore_run StdMulmod [uint_constructed, zero, guardedResult, guardedState]
/-- keccak256 of the bytes a `memory<bytes>` at `o` holds: the length word at `o`, the bytes after it. -/
@[solcore_law] theorem keccak_bytes_law (o : Word) (h : Heap)
    (fits : o.val + 32 + (Evm.readWord h.evm.memory o.val).val < wordModulus) :
    CallOutcome (applyFunction p KeccakBytes.instantiation KeccakBytes.evidence [memBytes o]) h
      (.ok (wrapped Sol.Std.std.bytes32.id
        (Evm.hashBytes (Evm.readBytes h.evm.memory (o.val + 32) (Evm.readWord h.evm.memory o.val).val))))
      (grow (grow h.evm (o.val + 32)) (Evm.rangeEnd (o.val + 32) (Evm.readWord h.evm.memory o.val).val)) := by
  have head : o.val + 32 ≤ wordModulus := by omega
  have start : (o.add w32).val = o.val + 32 := add_val o 32 (by omega)
  have keccak (cells : List Cell) := OpcodeLaw.keccak256 ext (o.add w32) (Evm.readWord h.evm.memory o.val)
    ⟨cells, grow h.evm (o.val + 32)⟩ _ _ (keccak_fits _ _ _ (by rw [start]; omega))
  simp only [start] at keccak
  solcore_run KeccakBytes [head, bytes32_constructed]

@[solcore_law] theorem sha256_bytes_law (o : Word) (h : Heap)
    (fits : o.val + 32 + (Evm.readWord h.evm.memory o.val).val < wordModulus) :
    CallOutcome (applyFunction p Sha256Bytes.instantiation Sha256Bytes.evidence [memBytes o]) h
      (hashResult (Word.ofNatModulo 2) sha256CallFailed (o.add w32) (Evm.readWord h.evm.memory o.val)
        (grow h.evm (o.val + 32)))
      (hashState (Word.ofNatModulo 2) sha256CallFailed (o.add w32) (Evm.readWord h.evm.memory o.val)
        (grow h.evm (o.val + 32))) := by
  have head : o.val + 32 ≤ wordModulus := by omega
  have start : (o.add w32).val = o.val + 32 := add_val o 32 (by omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 2) (o.add w32)
      (Evm.readWord h.evm.memory o.val) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl, start]
      have big : 32 < wordModulus := by decide
      split <;> omega)
  by_cases called : ((hashCall (Word.ofNatModulo 2) (o.add w32) (Evm.readWord h.evm.memory o.val)
      (grow h.evm (o.val + 32))).reply (advanced (grow h.evm (o.val + 32)))).word = Word.zero
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Sha256Bytes [head, guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, sha256CallFailed]
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Sha256Bytes [head, guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, bytes32_constructed, show (Word.zero : Word).val = 0 from rfl]
@[solcore_law] theorem ripemd160_bytes_law (o : Word) (h : Heap)
    (fits : o.val + 32 + (Evm.readWord h.evm.memory o.val).val < wordModulus) :
    CallOutcome (applyFunction p Ripemd160Bytes.instantiation Ripemd160Bytes.evidence [memBytes o]) h
      (hashResult (Word.ofNatModulo 3) ripemd160CallFailed (o.add w32) (Evm.readWord h.evm.memory o.val)
        (grow h.evm (o.val + 32)))
      (hashState (Word.ofNatModulo 3) ripemd160CallFailed (o.add w32) (Evm.readWord h.evm.memory o.val)
        (grow h.evm (o.val + 32))) := by
  have head : o.val + 32 ≤ wordModulus := by omega
  have start : (o.add w32).val = o.val + 32 := add_val o 32 (by omega)
  have call (g : Word) (h' : Heap) := staticcall_law ext g (Word.ofNatModulo 3) (o.add w32)
      (Evm.readWord h.evm.memory o.val) Word.zero w32 h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show (w32).val = 32 from rfl, show Word.zero.val = 0 from rfl, start]
      have big : 32 < wordModulus := by decide
      split <;> omega)
  by_cases called : ((hashCall (Word.ofNatModulo 3) (o.add w32) (Evm.readWord h.evm.memory o.val)
      (grow h.evm (o.val + 32))).reply (advanced (grow h.evm (o.val + 32)))).word = Word.zero
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Ripemd160Bytes [head, guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, ripemd160CallFailed]
  · have called' := called
    simp only [hashCall] at called'
    solcore_run Ripemd160Bytes [head, guardedResult, guardedState, called', called, hashResult, hashState, hashCalled,
      hashCall, bytes32_constructed, show (Word.zero : Word).val = 0 from rfl]
end

end Solcore.Prove.StdLaws
