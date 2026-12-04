import Solcore.Prove.Tactic.ERC20.Prepared
import Solcore.Evm.Operations

namespace Solcore.Prove.Tactic.ERC20
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

/-- The one-word constructor of address or uint256. -/
def wrapped (id : Resolved.DeclarationId) (w : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [], [.word], TypeSystem.Ty.nominal id []⟩ [.word w]

/-- The storage constructor is generic in the type of its contents. -/
def storageRef (id : Resolved.DeclarationId) (ty : TypeSystem.Ty) (k : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty)], [.word], TypeSystem.Ty.nominal id [ty]⟩ [.word k]

scoped notation "addressValue" => wrapped Sol.Std.std.address.id
scoped notation "uintValue" => wrapped Sol.Std.std.uint256.id
scoped notation "storedAt" => storageRef Sol.Std.std.storage.id
scoped notation "uintTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
scoped notation "addressTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)
scoped notation "mappingTy(" t ")" =>
  TypeSystem.Ty.application (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.mapping.id)) addressTy) t

def mapSlot (slot key : Word) : Word := Evm.hashBytes (Evm.wordBytes slot ++ Evm.wordBytes key)

def hashMemory (slot key : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord (Evm.writeWord s.memory 0 slot) 32 key,
           memorySize := max s.memorySize 64 }

def allowanceSlot (owner spender : Word) : Word :=
  mapSlot (mapSlot (Word.ofNatModulo 5) owner) spender

/-- The six field positions are determined by the loaded size methods. The allowance mapping
starts at slot five. Both mapping lookups use the first 64 bytes of scratch memory. -/
def afterApprove (s : Evm.State) (owner spender amount : Word) : Evm.State :=
  Evm.sstore (allowanceSlot owner spender) amount
    (hashMemory (mapSlot (Word.ofNatModulo 5) owner) spender
      (hashMemory (Word.ofNatModulo 5) owner s))

theorem hash_input (mem : Nat → Evm.Byte) (x y : Word) :
    Evm.readBytes (Evm.writeWord (Evm.writeWord mem 0 x) 32 y) 0 64 =
      Evm.wordBytes x ++ Evm.wordBytes y := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have hi : i < 64 := by simpa using left
    by_cases lo : i < 32
    · rw [List.getElem_append_left (by simpa using lo)]
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, lo, Nat.not_le.mpr lo]
    · have ge := Nat.le_of_not_gt lo
      rw [List.getElem_append_right (by simpa using ge)]
      simp [Evm.readBytes, Evm.writeWord, Evm.writeBytes, ge, hi]

abbrev AddLaw (p : SourceSemantics.Program) := ∀ (x y : Word) (h : Heap),
  CallOutcome (applyFunction p Add.instantiation [] [.word x, .word y]) h (.ok (.word (x.add y))) h.evm

abbrev MStoreLaw (p : SourceSemantics.Program) := ∀ (o x : Word) (h : Heap) final,
  Evm.mstore o x h.evm = .next none final →
  CallOutcome (applyFunction p Mstore.instantiation [] [.word o, .word x]) h (.ok .unit) final

abbrev KeccakLaw (p : SourceSemantics.Program) := ∀ (o n : Word) (h : Heap) hash final,
  Evm.keccak256 o n h.evm = .next (some hash) final →
  CallOutcome (applyFunction p Keccak.instantiation [] [.word o, .word n]) h (.ok (.word hash)) final

abbrev SStoreLaw (p : SourceSemantics.Program) := ∀ (k v : Word) (h : Heap),
  CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm)

/-- Only the assembly functions called by approve. Each std law below the method can use
its own opcode premises independently. The memory laws include EVM memory expansion. -/
structure ApproveAssembly (p : SourceSemantics.Program) : Prop where
  caller : ∀ h : Heap, CallOutcome (applyFunction p Caller.instantiation [] []) h
    (.ok (addressValue (Evm.caller h.evm))) h.evm
  add : AddLaw p
  mstore : MStoreLaw p
  keccak256 : KeccakLaw p
  sstore : SStoreLaw p

attribute [solcore_law] ApproveAssembly.caller

@[solcore_law] theorem mstore_zero {p} (store : MStoreLaw p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word Word.zero, .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 0 v, memorySize := max h.evm.memorySize 32 } := by
  apply store
  rfl

@[solcore_law] theorem mstore_32 {p} (store : MStoreLaw p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word (Word.ofNatModulo 32), .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 32 v, memorySize := max h.evm.memorySize 64 } := by
  apply store
  rfl

@[solcore_law] theorem keccak_64 {p} (hash : KeccakLaw p) (h : Heap) :
    CallOutcome (applyFunction p Keccak.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 64)]) h
      (.ok (.word (Evm.hashBytes (Evm.readBytes h.evm.memory 0 64))))
      { h.evm with memorySize := max h.evm.memorySize 64 } := by
  apply hash
  rfl

end Solcore.Prove.Tactic.ERC20
