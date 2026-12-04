import Solcore.Prove.Std.Laws.Opcodes

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

open Lean Meta Elab Command in
/-- Name a kernel-reducible proof term built from loaded data. Like the loader's own
constants these definitions are used by kernel reduction and need no executable code. -/
elab "solcore_data " label:ident " : " ty:term " := " rhs:term : command => liftTermElabM do
  let type ← Term.elabType ty
  let value ← Term.elabTermEnsuringType rhs type
  Term.synthesizeSyntheticMVarsNoPostponing
  let name := (← getCurrNamespace) ++ label.getId
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwErrorAt rhs "expected closed loader data"
  Load.addData name type value
  setReducibleAttribute name

def discharge (sig : ProgramImplementationSignature) (types : List TypeSystem.Ty)
    (children : List TraitEvidence) : TraitEvidence :=
  .implementation (sig.head.applyParameters (sig.parameters.zip types)) (.declaration sig.id) children

def evidenceDictionary (entries : List TraitEvidence) : EvidenceEnvironment :=
  entries.map fun e => (e.goal, e)

/-- The one-word constructor of a nullary nominal type. -/
def wrapped (id : Resolved.DeclarationId) (w : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [], [.word], TypeSystem.Ty.nominal id []⟩ [.word w]

/-- The storage constructor is generic in the type of its contents. -/
def storageRef (id : Resolved.DeclarationId) (ty : TypeSystem.Ty) (k : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty)], [.word], TypeSystem.Ty.nominal id [ty]⟩ [.word k]

solcore_data addressValue : Word → Value := wrapped Sol.Std.std.address.id
solcore_data uintValue : Word → Value := wrapped Sol.Std.std.uint256.id
scoped notation "storedAt" => storageRef Sol.Std.std.storage.id
scoped notation "uintTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
scoped notation "addressTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)

/-- Name constructor expressions when a callee law takes a wrapped value. -/
theorem address_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.address.id, 0⟩, [], [.constructor (.builtin .word)], addressTy⟩
      [.word w] = addressValue w := rfl

theorem uint_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.uint256.id, 0⟩, [], [.constructor (.builtin .word)], uintTy⟩
      [.word w] = uintValue w := rfl

solcore_data mapType : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty := fun k v =>
  TypeSystem.Ty.application (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.mapping.id)) k) v

scoped notation "mappingTy(" t ")" => mapType addressTy t

def mapSlot (slot key : Word) : Word := Evm.hashBytes (Evm.wordBytes slot ++ Evm.wordBytes key)

def hashMemory (slot key : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord (Evm.writeWord s.memory 0 slot) 32 key,
           memorySize := max s.memorySize 64 }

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

@[solcore_law] theorem mstore_zero {p} (ext : Sol.Std.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word Word.zero, .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 0 v, memorySize := max h.evm.memorySize 32 } := by
  apply OpcodeLaw.mstore ext
  rfl

@[solcore_law] theorem mstore_32 {p} (ext : Sol.Std.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (applyFunction p Mstore.instantiation [] [.word (Word.ofNatModulo 32), .word v]) h (.ok .unit)
      { h.evm with memory := Evm.writeWord h.evm.memory 32 v, memorySize := max h.evm.memorySize 64 } := by
  apply OpcodeLaw.mstore ext
  rfl

@[solcore_law] theorem keccak_64 {p} (ext : Sol.Std.program.Extends p) (h : Heap) :
    CallOutcome (applyFunction p Keccak.instantiation [] [.word Word.zero, .word (Word.ofNatModulo 64)]) h
      (.ok (.word (Evm.hashBytes (Evm.readBytes h.evm.memory 0 64))))
      { h.evm with memorySize := max h.evm.memorySize 64 } := by
  apply OpcodeLaw.keccak256 ext
  rfl

/-- The last mapping hash overwrites the same 64 bytes as all its predecessors. -/
@[solcore_eval] theorem hashMemory_last (a b c d : Word) (s : Evm.State) :
    hashMemory a b (hashMemory c d s) = hashMemory a b s := by
  have mem : Evm.writeWord (Evm.writeWord (hashMemory c d s).memory 0 a) 32 b =
      Evm.writeWord (Evm.writeWord s.memory 0 a) 32 b := by
    funext i
    by_cases lo : i < 32 <;> by_cases hi : i < 64 <;>
      simp [hashMemory, Evm.writeWord, Evm.writeBytes, Nat.le_of_not_gt, *]
  unfold hashMemory at mem ⊢
  simp only [mem, Nat.max_assoc, Nat.max_self]

@[solcore_eval] theorem hashMemory_sstore (a b k v : Word) (s : Evm.State) :
    hashMemory a b (Evm.sstore k v s) = Evm.sstore k v (hashMemory a b s) := rfl

@[solcore_eval] theorem storage_hashMemory (a b : Word) (s : Evm.State) :
    (hashMemory a b s).storage = s.storage := rfl

@[solcore_eval] theorem caller_hashMemory (a b : Word) (s : Evm.State) :
    Evm.caller (hashMemory a b s) = Evm.caller s := rfl

@[solcore_eval] theorem storage_same (k v : Word) (s : Evm.State) :
    (Evm.sstore k v s).storage k = v := Evm.sload_sstore_same k v s

@[solcore_eval] theorem storage_other (k other v : Word) (s : Evm.State) (diff : other ≠ k) :
    (Evm.sstore k v s).storage other = s.storage other :=
  Evm.sload_sstore_other k other v s diff

end Solcore.Prove.StdLaws
