import Solcore.Core.Syntax

/-!
# Linked code images

The EVM's object view records a section's exact bytes, its path in the object tree
and the extents of its direct children. `CodeImage.resolve` looks up a symbol
in a `CodeImage.Image`.
-/

set_option autoImplicit false

namespace Solcore.Evm.CodeImage

structure Extent where
  offset : Nat
  size : Nat
  deriving Repr, BEq

structure Embed extends Extent where
  name : String
  deriving Repr, BEq

structure Image where
  path : List String
  bytes : List UInt8
  embeds : List Embed := []
  deriving Repr, BEq

def unique {α : Type} [BEq α] (values : List α) : Bool :=
  (values.eraseDups).length == values.length

/-- The current object's extent excludes any appended constructor arguments. -/
def resolve (image : Image) (symbol : String) : Except String Extent :=
  if image.path.getLast? == some symbol then pure ⟨0, image.bytes.length⟩
  else match image.embeds.filter (·.name == symbol) with
    | [embedded] => pure embedded.toExtent
    | [] => .error s!"unknown linked object symbol: {symbol}"
    | _ => .error s!"ambiguous linked object symbol: {symbol}"

end Solcore.Evm.CodeImage
