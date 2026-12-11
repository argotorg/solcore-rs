import StdProofs.Clear
import StdProofs.Hashes
import StdProofs.OpcodesMemory

/-!
# `raw_call`

`std.raw_call` at its two payload types, `memory_ref` and `memory<bytes>`: a CALL with the
outside's gas answer at the cursor, the payload in and nothing out, then the return data copied
into a fresh `memory<bytes>` at the free pointer. `rawCallAlloc_law` is the `allocate_memory`
step it takes, kept unregistered.
-/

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
local notation "memBytes" => storageRef Sol.Std.std.memory.id bytesTy

solcore_prepare Sol.Std.std.allocate_memory.definition as RawCallAlloc
solcore_prepare Sol.Std.std.raw_call.definition as RawCallRef at [refTy] with evidenceDictionary [sizeRef, ptrRef]
solcore_prepare Sol.Std.std.raw_call.definition as RawCallBytes at [TypeSystem.Ty.nominal Sol.Std.std.memory.id [bytesTy]]
  with evidenceDictionary [discharge Sol.Std.std.«impl#MemorySize<memory(bytes)>».signature [] [],
    discharge Sol.Std.std.«impl#MemoryPointer<memory(bytes)>».signature [] []]

/-- The CALL `raw_call` makes: `len` bytes at `ptr` in, nothing out. -/
def rawCallArgs (g target value ptr len : Word) : Evm.CallArgs :=
  ⟨.call, g, target, value, ptr, len, Word.zero, Word.zero⟩

/-- The outside's reply to it from the state `t` the call runs in. -/
def rawCallReply (g target value ptr len : Word) (t : Evm.State) : Evm.Answer := (rawCallArgs g target value ptr len).reply t
/-- The parent after it. -/
def rawCalled (g target value ptr len : Word) (t : Evm.State) : Evm.State := (rawCallArgs g target value ptr len).after t

/-- The length of the return data, as RETURNDATASIZE gives it. -/
def rawCallLength (g target value ptr len : Word) (t : Evm.State) : Word :=
  Word.ofNatModulo (rawCallReply g target value ptr len t).bytes.length

/-- What `raw_call` gives: whether the call succeeded, and a `memory<bytes>` at the old free pointer. -/
noncomputable def rawCallResult (g target value ptr len : Word) (t : Evm.State) : Value :=
  .product (.bool (decide ((rawCallReply g target value ptr len t).word ≠ Word.zero))) (memBytes (freePtr t))

/-- The state it leaves: the return data copied to a fresh `memory<bytes>` at the old free pointer,
its length word first, and the free pointer moved past it. -/
def rawCallState (g target value ptr len : Word) (t : Evm.State) : Evm.State :=
  memoryWritten (storeAt (storeAt (grow (rawCalled g target value ptr len t) 96) 64
      ((freePtr t).add ((w32).add (rawCallLength g target value ptr len t))))
      (freePtr t).val (rawCallLength g target value ptr len t))
    ((freePtr t).add w32).val (Evm.rangeEnd ((freePtr t).add w32).val (rawCallLength g target value ptr len t).val)
    (copySlice (rawCallReply g target value ptr len t).bytes (Word.zero : Word).val
      (rawCallLength g target value ptr len t).val)

/-- Name the `memory<bytes>` a body builds with `memory(ptr)`. -/
theorem memoryBytes_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.memory.id, 0⟩, [(⟨Sol.Std.std.memory.id, 0⟩, bytesTy)],
      [.constructor (.builtin .word)],
      (TypeSystem.Ty.constructor (.declaration Sol.Std.std.memory.id)).application bytesTy⟩ [.word w] = memBytes w := rfl

theorem returndata_storeAt (s : Evm.State) (o : Nat) (v : Word) : (storeAt s o v).returndata = s.returndata := rfl
theorem returndata_grow (s : Evm.State) (n : Nat) : (grow s n).returndata = s.returndata := rfl

theorem freePtr_rawCalled (g target value ptr len : Word) (t : Evm.State) :
    freePtr (rawCalled g target value ptr len t) = freePtr t := by
  simp [freePtr, rawCalled, rawCallArgs, Evm.CallArgs.after, Evm.CallArgs.applyReply, show (Word.zero : Word).val = 0 from rfl]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

theorem rawCallAlloc_law (size : Word) (h : Heap) (room : (freePtr h.evm).val + size.val < wordModulus) :
    CallOutcome (applyFunction p RawCallAlloc.instantiation [] [.word size]) h
      (.ok (.word (freePtr h.evm))) (storeAt (grow h.evm 96) 64 ((freePtr h.evm).add size)) := by
  have sum : ((freePtr h.evm).add size).val = (freePtr h.evm).val + size.val := Nat.mod_eq_of_lt room
  have noWrap : ¬ ((freePtr h.evm).add size < freePtr h.evm) := by
    intro below
    have : ((freePtr h.evm).add size).val < (freePtr h.evm).val := below
    omega
  solcore_run RawCallAlloc [noWrap]

/-- `raw_call` with a `memory_ref` payload whose bytes fit in memory, and room above the free
pointer for the return data. -/
@[solcore_law] theorem rawCall_ref_law (target value ptr len : Word) (h : Heap) (fits : ptr.val + len.val ≤ wordModulus)
    (room : (freePtr h.evm).val + 32 + (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len
      (advanced h.evm)).bytes.length < wordModulus) :
    CallOutcome (applyFunction p RawCallRef.instantiation RawCallRef.evidence
      [addressValue target, uintValue value, memoryRefValue ptr len]) h
      (.ok (rawCallResult (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)))
      (rawCallState (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)) := by
  have call (g : Word) (h' : Heap) := call_law ext g target value ptr len Word.zero Word.zero h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show Word.zero.val = 0 from rfl]
      split <;> omega)
  dsimp only at call
  have fp := freePtr_rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)
  have size : Evm.returndatasize (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)) =
      rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm) := rfl
  have lengthVal : (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)).val =
      (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)).bytes.length := Nat.mod_eq_of_lt (by omega)
  have sizeVal : ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm))).val =
      32 + (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)).bytes.length := by
    rw [← lengthVal]
    simp only [Word.add, Word.ofNatModulo, Fin.val_add]
    rw [Nat.mod_eq_of_lt (show 32 < wordModulus by decide)]
    exact Nat.mod_eq_of_lt (by rw [lengthVal]; omega)
  have startVal : ((freePtr h.evm).add w32).val = (freePtr h.evm).val + 32 := add_val _ 32 (by omega)
  have alloc (cells : List Cell) := rawCallAlloc_law ext ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)))
    ⟨cells, rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)⟩ (by
      show (freePtr (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm))).val + _ < _
      rw [fp, sizeVal]
      show (freePtr h.evm).val + _ < _
      omega)
  have store (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have copy (cells : List Cell) := returndatacopy_op ext ((freePtr h.evm).add w32) Word.zero
    (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm))
    ⟨cells, storeAt (storeAt (grow (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)) 96) 64
      ((freePtr h.evm).add ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)))))
      (freePtr h.evm).val (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm))⟩
    (by
      show 0 + _ ≤ (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value ptr len (advanced h.evm)).bytes.length
      omega)
    (by rw [startVal]; omega)
  simp only [fp] at alloc
  simp only [rawCalled, rawCallArgs] at alloc copy size fp
  solcore_run RawCallRef [size, fp, memoryBytes_constructed, returndata_storeAt, returndata_grow,
    Evm.CallArgs.after_returndata, rawCallResult, rawCallState, rawCalled, rawCallArgs, rawCallReply,
    show (freePtr (advanced h.evm)) = freePtr h.evm from rfl]

/-- `raw_call` with a `memory<bytes>` payload whose bytes fit in memory, and room above the free
pointer for the return data. Reading the payload's length grows memory over its length word. -/
@[solcore_law] theorem rawCall_bytes_law (target value o : Word) (h : Heap)
    (fits : o.val + 32 + (Evm.readWord h.evm.memory o.val).val < wordModulus)
    (room : (freePtr h.evm).val + 32 + (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))).bytes.length < wordModulus) :
    CallOutcome (applyFunction p RawCallBytes.instantiation RawCallBytes.evidence
      [addressValue target, uintValue value, memBytes o]) h
      (.ok (rawCallResult (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))))
      (rawCallState (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))) := by
  have head : o.val + 32 ≤ wordModulus := by omega
  have start : (o.add w32).val = o.val + 32 := add_val o 32 (by omega)
  have call (g : Word) (h' : Heap) := call_law ext g target value (o.add w32) (Evm.readWord h.evm.memory o.val)
    Word.zero Word.zero h' (by
      simp [Evm.CallArgs.extent, Evm.rangeEnd, show Word.zero.val = 0 from rfl, start]
      split <;> omega)
  dsimp only at call
  have fp := freePtr_rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))
  have size : Evm.returndatasize (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))) =
      rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)) := rfl
  have lengthVal : (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))).val =
      (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))).bytes.length := Nat.mod_eq_of_lt (by omega)
  have sizeVal : ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)))).val =
      32 + (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))).bytes.length := by
    have lv := lengthVal
    generalize rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)) = L at lv ⊢
    rw [← lv]
    simp only [Word.add, Word.ofNatModulo, Fin.val_add]
    rw [Nat.mod_eq_of_lt (show 32 < wordModulus by decide)]
    exact Nat.mod_eq_of_lt (by rw [lv]; omega)
  have startVal : ((freePtr h.evm).add w32).val = (freePtr h.evm).val + 32 := add_val _ 32 (by omega)
  have alloc (cells : List Cell) := rawCallAlloc_law ext ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))))
    ⟨cells, rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))⟩ (by
      show (freePtr (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)))).val + _ < _
      rw [fp, sizeVal]
      show (freePtr h.evm).val + _ < _
      omega)
  have store (v : Word) (h' : Heap) := mstore_law ext (freePtr h.evm) v h' (by omega)
  have copy (cells : List Cell) := returndatacopy_op ext ((freePtr h.evm).add w32) Word.zero
    (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)))
    ⟨cells, storeAt (storeAt (grow (rawCalled (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))) 96) 64
      ((freePtr h.evm).add ((w32).add (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))))))
      (freePtr h.evm).val (rawCallLength (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32)))⟩
    (by
      show 0 + _ ≤ (rawCallReply (h.evm.outside.gasAt h.evm.outside.cursor) target value (o.add w32) (Evm.readWord h.evm.memory o.val) (grow (advanced h.evm) (o.val + 32))).bytes.length
      omega)
    (by rw [startVal]; omega)
  simp only [fp] at alloc
  simp only [rawCalled, rawCallArgs] at alloc copy size fp
  solcore_run RawCallBytes [size, fp, memoryBytes_constructed, returndata_storeAt, returndata_grow,
    Evm.CallArgs.after_returndata, rawCallResult, rawCallState, rawCalled, rawCallArgs, rawCallReply,
    show freePtr (grow (advanced h.evm) (o.val + 32)) = freePtr h.evm from rfl, head,
    show Evm.readWord (advanced h.evm).memory o.val = Evm.readWord h.evm.memory o.val from rfl]
end

end Solcore.Prove.StdLaws
