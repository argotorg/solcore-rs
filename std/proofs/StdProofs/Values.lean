import StdProofs.Opcodes
import StdProofs.Base.Types
import StdProofs.MappingHash
import Solcore.Prove.Tactic.Values

/-! Values of std's one-word types (`addressValue`, `uintValue`) and the storage and caller facts
of `sstore` that the later laws share. std's types are `Base/Types`', the memory of a mapping hash
is `MappingHash`'s; both are imported here, so a file importing `Values` has them. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_data addressValue : Word → Value := nominalWord Sol.Std.std.address.id
solcore_data uintValue : Word → Value := nominalWord Sol.Std.std.uint256.id

/-- Name constructor expressions when a callee law takes a wrapped value. -/
@[solcore_constructed] theorem address_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.address.id, 0⟩, [], [.constructor (.builtin .word)], addressTy⟩
      [.word w] = addressValue w := rfl

@[solcore_constructed] theorem uint_constructed (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.uint256.id, 0⟩, [], [.constructor (.builtin .word)], uintTy⟩
      [.word w] = uintValue w := rfl

@[solcore_eval] theorem caller_sstore (k v : Word) (s : Evm.State) :
    Evm.caller (Evm.sstore k v s) = Evm.caller s := rfl

@[solcore_eval] theorem storage_same (k v : Word) (s : Evm.State) :
    (Evm.sstore k v s).storage k = v := Evm.sload_sstore_same k v s

@[solcore_eval] theorem storage_other (k other v : Word) (s : Evm.State) (diff : other ≠ k) :
    (Evm.sstore k v s).storage other = s.storage other :=
  Evm.sload_sstore_other k other v s diff

end Solcore.Prove.StdLaws
