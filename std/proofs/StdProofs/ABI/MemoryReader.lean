import StdProofs.ABI.Reader
import StdProofs.MemoryBytes

/-! The memory reader `MemoryWordReader` under an `ABIDecoder`: the memory side of
`ABI/Reader`'s calldata decoder. `solcore_abi_memory_reader ty as L` proves the decoder's `read`
and `advance` at `ty`. `solcore_abi_memory_word_decode` proves a one-word `decode` at the memory
reader, for a type whose `decode` is `read(advance(ptr, off))` followed by its constructor.

`read` grows memory to the word it reads (`grow`). A reader past its end fails with
`ABIInputTruncated()`, as `MemoryBytes`' reader laws say; the laws here are stated within the
end. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)
open UnitABI (grow)

-- `MemoryWordReader` as a type, and its `WordReader` evidence.
solcore_data memoryReaderTy : TypeSystem.Ty := .nominal Sol.Std.std.MemoryWordReader.id []
solcore_data memoryReaderMember : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#WordReader<MemoryWordReader>».signature [] []
-- An `ABIDecoder` of `ty` over the memory reader `MemoryWordReader(ptr, last)`.
solcore_data memoryDecoderValue : TypeSystem.Ty → Word → Word → Value := fun ty ptr last =>
  let id := Sol.Std.std.ABIDecoder.id
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty), (⟨id, 1⟩, memoryReaderTy)], [memoryReaderTy],
    TypeSystem.Ty.nominal id [ty, memoryReaderTy]⟩ [memoryReader ptr last]

/-- The decoder's `read` and `advance` at the type `ty` over the memory reader. -/
elab "solcore_abi_memory_reader " ty:term " as " label:ident : command => do
  let sub (n : Name) := mkIdentFrom label (label.getId ++ n)
  let read := sub `Read
  let advance := sub `Advance
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».read.definition
    as $read at [$ty, memoryReaderTy] with evidenceDictionary [memoryReaderMember]))
  elabCommand (← `(solcore_prepare Sol.Std.std.«impl#WordReader<ABIDecoder($0,$1)>».advance.definition
    as $advance at [$ty, memoryReaderTy] with evidenceDictionary [memoryReaderMember]))
  elabCommand (← `(@[solcore_law] theorem $(sub `read) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr last : Word) (h : Heap) (bound : ptr.val + 32 ≤ last.val) :
      CallOutcome (invokeBody p ($(sub `Read.body) p) $(sub `Read.evidence) [memoryDecoderValue $ty ptr last]) h
        (.ok (.word (Evm.readWord h.evm.memory ptr.val))) (grow h.evm (ptr.val + 32)) := by
    have readAt (cells : List Cell) := memReaderRead_law ext ptr last ⟨cells, h.evm⟩ bound
    solcore_run $read:ident [memoryDecoderValue]))
  elabCommand (← `(@[solcore_law] theorem $(sub `advance) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr last off : Word) (h : Heap) (bound : ptr.val + off.val ≤ last.val) :
      CallOutcome (invokeBody p ($(sub `Advance.body) p) $(sub `Advance.evidence)
          [memoryDecoderValue $ty ptr last, .word off]) h
        (.ok (memoryDecoderValue $ty (ptr.add off) last)) h.evm := by
    have step (cells : List Cell) := memReaderAdvance_law ext ptr last off ⟨cells, h.evm⟩ bound
    solcore_run $advance:ident [memoryDecoderValue]))

/-- The `decode` of the one-word type `T` (named by its declaration, `Sol.Std.<module>.T`) at the
memory reader, with its reader `L.Reader`: the word at `ptr + off` through the type's constructor
`value`, checked by `clean` (a revert with `DirtyHigherBitsForInteger()` on a dirty word), or
unchecked without `checking`. -/
syntax "solcore_abi_memory_word_decode " ident " as " ident &" giving " ident (&" checking " ident)?
  &" named " ident : command

elab_rules : command
  | `(solcore_abi_memory_word_decode $decl:ident as $label:ident giving $v:ident $[checking $c?]? named $law:ident) => do
    let sub (n : Name) := mkIdentFrom label (label.getId ++ n)
    let t := decl.getId.getString!
    let module := decl.getId.getPrefix
    let decode := mkIdent ((module.str s!"impl#ABIDecode<ABIDecoder({t},$0),{t}>").str "decode" |>.str "definition")
    let ty ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(mkIdent (decl.getId.str "id"))))
    let reader := label.getId ++ `Reader
    elabCommand (← `(solcore_abi_memory_reader $ty as $(mkIdent reader)))
    elabCommand (← `(solcore_prepare $decode as $label at [memoryReaderTy] with evidenceDictionary [memoryReaderMember]))
    let raw ← `(Evm.readWord h.evm.memory (ptr.val + off.val))
    let after ← `(grow h.evm (ptr.val + off.val + 32))
    let (result, state, run) ← match c? with
      | some c => pure (← `(guardedResult (decide ($c $raw)) ($v $raw) dirtyInteger),
          ← `(guardedState (decide ($c $raw)) dirtyInteger $after),
          ← `(tactic| by_cases clean : $c (Evm.readWord h.evm.memory (ptr.add off).val) <;>
            solcore_run $label:ident [guardedResult, guardedState, $c:ident, clean]))
      | none => pure (← `(.ok ($v $raw)), after, ← `(tactic| solcore_run $label:ident))
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Sol.Std.program.Extends p)
        (ptr last off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ last.val) :
        CallOutcome (invokeBody p ($(sub `body) p) $(sub `evidence) [memoryDecoderValue $ty ptr last, .word off]) h
          $result $state := by
      have room := last.isLt
      have a : ptr.val + off.val ≤ last.val := by omega
      have cursor : (ptr.add off).val = ptr.val + off.val := cursor_add_val ptr off (by omega)
      have b : (ptr.add off).val + 32 ≤ last.val := by omega
      have step (cells : List Cell) := $(mkIdent (reader ++ `advance)) ext ptr last off ⟨cells, h.evm⟩ a
      have get (cells : List Cell) := $(mkIdent (reader ++ `read)) ext (ptr.add off) last ⟨cells, h.evm⟩ b
      rw [← cursor]
      $run:tactic))

end Solcore.Prove.StdLaws
