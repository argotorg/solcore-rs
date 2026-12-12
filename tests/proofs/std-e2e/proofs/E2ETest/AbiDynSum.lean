import StdProofs
import Sol.Main

/-! `tests/e2e/abi-dyn-sum`, the module `abi_dyn_sum` of `Sol.Main`: the enum `DynSum`, whose
`Blob(memory<bytes>)` makes it dynamic. `solcore_abi_decode_variant` gives the SAIL writer's
generated decode one law per variant; `decode_small` and `decode_blob` apply them with the
payloads' decoders. -/
namespace Solcore.Prove.E2ETest.AbiDynSum
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (storageRef)

local notation "dynTy" => TypeSystem.Ty.nominal Sol.Main.abi_dyn_sum.DynSum.id []
local notation "memBytesTy" =>
  TypeSystem.Ty.application (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.memory.id))
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

solcore_abi_decode_variant Sol.Main.abi_dyn_sum.DynSum as DynDecode in Sol.Main.program
  | Small "Small(uint256)" : uintTy by UintDecode
  | Blob "Blob(bytes)" : memBytesTy by MemoryBytesDecode
  using [UintAttribs.static, MemoryBytesAttribs.static, BytesAttribs.static, Entry.SigUint.bytes, SigMemBytes.bytes]

/-- Where a `DynSum` value's tag word is: its head word's offset from `ptr`. -/
abbrev tagAt (ptr off : Word) (s : Evm.State) : Word := ptr.add (Evm.calldataload (ptr.add off) s)

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem decode_small (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (inner : (tagAt ptr off h.evm).val + 64 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (tagAt ptr off h.evm) h.evm = DynDecode.Small.tag) :
    CallOutcome (invokeBody p (DynDecode.body p) DynDecode.evidence [decoderValue dynTy ptr, .word off]) h
      (.ok (.constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 0⟩, [], [uintTy], dynTy⟩
        [uintValue (wordAt h.evm ((tagAt ptr off h.evm).val + 32))])) h.evm := by
  have v32 : (Word.ofNatModulo 32 : Word).val = 32 := rfl
  refine DynDecode.Small.law ext ptr off _ h _ bound head body (by unfold tagAt at inner; omega) tag fun cells => ?_
  have law := UintDecode.law (Sol.Main.extends.trans ext) (tagAt ptr off h.evm) (Word.ofNatModulo 32)
    ⟨cells, h.evm⟩ (by rw [v32]; omega)
  rw [v32] at law
  exact law

theorem decode_blob (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val)
    (inner : (tagAt ptr off h.evm).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (tag : Evm.calldataload (tagAt ptr off h.evm) h.evm = DynDecode.Blob.tag)
    (ok : BytesLikeDecodes (tagAt ptr off h.evm) (Word.ofNatModulo 32) h.evm) :
    CallOutcome (invokeBody p (DynDecode.body p) DynDecode.evidence [decoderValue dynTy ptr, .word off]) h
      (.ok (.constructed ⟨⟨Sol.Main.abi_dyn_sum.DynSum.id, 1⟩, [], [memBytesTy], dynTy⟩
        [storageRef Sol.Std.std.memory.id
          (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))
          (freePtr h.evm)]))
      (bytesLikeDecodeState (tagAt ptr off h.evm) (Word.ofNatModulo 32) h.evm) :=
  DynDecode.Blob.law ext ptr off _ h _ bound head body inner tag fun cells =>
    MemoryBytesDecode.law (Sol.Main.extends.trans ext) (tagAt ptr off h.evm) (Word.ofNatModulo 32) ⟨cells, h.evm⟩ ok

end

section Entry
open StdLaws.Entry

solcore_prepare_entry Sol.Main.abi_dyn_sum.DynSumArr.contract as DynEntry

local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (DynEntry.Runtime.body main) [] []

/-- A selector no row matches, without payment, reverts with the default fallback's selector. -/
theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (miss : Misses DynEntry.rows s) (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  DynEntry.certificate.revertsExact (.refl _) Sol.Main.faultCatalog (DynEntry.default_zero (.refl _) s fits miss zero)

/-- Every method and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (paid : Evm.callvalue s ≠ Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply DynEntry.certificate.allRevert (.refl _) Sol.Main.faultCatalog fits
    (DynEntry.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ DynEntry.rows at member
  simp only [DynEntry.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact DynEntry.Methods.smallOf.rejects_value (.refl _) (enter s) paid
  · exact DynEntry.Methods.blobOf.rejects_value (.refl _) (enter s) paid

end Entry

end Solcore.Prove.E2ETest.AbiDynSum
