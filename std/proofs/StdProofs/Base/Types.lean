import SolStd.Std
import Solcore.Prove.Tactic.Values

/-! std's types, written one way, and the simp set that names a constructed value.

A type is written in constructor form, `Ty.constructor (.declaration X.id)` or
`Ty.constructor (.builtin b)`: the form a loaded body's types and instantiations take, so a statement
matches them by syntax. `Ty.nominal X.id []` is the same type, but `simp` and `rw` see it only after
unfolding `nominal`, `applyMany` and `List.foldl`.

- In `StdLaws`' scope (open wherever `StdLaws` is): `uintTy`, `addressTy`, `boolTy`, `bytes4Ty`,
  `storedAt` (a storage reference), `mappingTy(t)` (a mapping from `address`).
- In `StdLaws.StdTypes`' scope (`open StdTypes`): `wordTy`, `bytes32Ty`, `stringTy`, `bytesTy`,
  `storageTy(t)`. Several files still declare these names locally; Lean reports a use as ambiguous
  where a local and a scoped notation of one name are both active, so a file opens `StdTypes` when it
  drops its local copies.
- `@[solcore_constructed]`: lemmas that name a constructor expression (`address_constructed`), for
  a run whose callee law takes a wrapped value. -/

register_simp_attr solcore_constructed

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval

scoped notation "uintTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
scoped notation "addressTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)
scoped notation "boolTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
scoped notation "bytes4Ty" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes4.id)
scoped notation "storedAt" => storageRef Sol.Std.std.storage.id

-- std's `mapping(k, v)`.
solcore_data mapType : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty := fun k v =>
  TypeSystem.Ty.application (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.mapping.id)) k) v

scoped notation "mappingTy(" t ")" => mapType addressTy t

namespace StdTypes

scoped notation "wordTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.word)
scoped notation "stringTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string)
scoped notation "bytes32Ty" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id)
scoped notation "bytesTy" =>
  TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)
/-- std's `storage(t)`, the type of a storage reference to a `t`. -/
scoped notation "storageTy(" t ")" =>
  TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.storage.id)) t

end StdTypes

end Solcore.Prove.StdLaws
