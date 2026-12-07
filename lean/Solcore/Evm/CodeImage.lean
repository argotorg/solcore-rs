import Solcore.Core.Syntax

/-!
# Linked code images

The image model that the Hull frontend and the EVM's object view share: a section's exact
bytes, its path in the object tree and the extents of its direct children. `validateTree`
checks a complete inventory against the expected tree, each child's bytes against its exact
slice of the parent. Main declarations: `CodeImage.Image`, `CodeImage.resolve`,
`CodeImage.validateTree`.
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

def select (images : List Image) (path : List String) : Except String Image :=
  match images.filter (·.path == path) with
  | [image] => pure image
  | [] => .error s!"no linked byte image for object {reprStr path}"
  | _ => .error s!"duplicate linked byte image for object {reprStr path}"

/-- Require complete, unambiguous image coverage and exact direct-child bytes. Each entry of
`expected` is an object path with the names of its direct children. A symbol's offsets are
relative to its containing image. Nested symbols stay in the child image, matching the
backend's section-local linker namespace. -/
def validateTree (expected : List (List String × List String)) (images : List Image) :
    Except String Unit := do
  unless unique (images.map Image.path) do throw "duplicate linked object paths"
  unless images.length = expected.length do throw "linked image inventory differs from Hull objects"
  for image in images do
    unless expected.any (fun item => item.1 == image.path) do
      throw s!"linked image has no Hull object: {reprStr image.path}"
  for (path, children) in expected do
    let image ← select images path
    unless image.bytes.length < Core.wordModulus do throw "linked image exceeds the word address space"
    unless unique children && unique (image.embeds.map Embed.name) do
      throw s!"duplicate embedded object names in {reprStr path}"
    unless children.length = image.embeds.length &&
        children.all (fun name => image.embeds.any (·.name == name)) do
      throw s!"embedded symbols differ from direct Hull children in {reprStr path}"
    for embedded in image.embeds do
      if path.getLast? == some embedded.name then
        throw s!"embedded name shadows its containing object: {embedded.name}"
      unless embedded.offset + embedded.size ≤ image.bytes.length do
        throw s!"embedded symbol lies outside its image: {embedded.name}"
      let child ← select images (path ++ [embedded.name])
      unless embedded.size = child.bytes.length &&
          (image.bytes.drop embedded.offset).take embedded.size == child.bytes do
        throw s!"embedded bytes differ from the child image: {embedded.name}"
    for (embedded, index) in image.embeds.zipIdx do
      for later in image.embeds.drop (index + 1) do
        unless embedded.size = 0 || later.size = 0 ||
            embedded.offset + embedded.size ≤ later.offset ||
            later.offset + later.size ≤ embedded.offset do
          throw s!"overlapping embedded symbols: {embedded.name}, {later.name}"

/-- The current object's extent excludes any appended constructor arguments. -/
def resolve (image : Image) (symbol : String) : Except String Extent :=
  if image.path.getLast? == some symbol then pure ⟨0, image.bytes.length⟩
  else match image.embeds.filter (·.name == symbol) with
    | [embedded] => pure embedded.toExtent
    | [] => .error s!"unknown linked object symbol: {symbol}"
    | _ => .error s!"ambiguous linked object symbol: {symbol}"

/-- Init code sees its constructor input appended to the compiled section.
Runtime code uses an empty suffix. No byte lengths or contents are fabricated. -/
def executionBytes (image : Image) (constructorArguments : List UInt8 := []) :
    Except String (List UInt8) :=
  if image.bytes.length + constructorArguments.length < Core.wordModulus then
    pure (image.bytes ++ constructorArguments)
  else .error "executing code exceeds the word address space"

end Solcore.Evm.CodeImage
