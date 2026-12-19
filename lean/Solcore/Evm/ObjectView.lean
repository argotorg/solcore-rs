import Solcore.Evm.CodeImage

/-!
# The object view of a frame

What the object builtins read of the linked artifact that a frame runs: the running section's
exact bytes and direct children, its raw data items, the immutables it reads and the template
it patches, and the libraries bound in it. `Solcore.Evm.State.objectView?` carries one;
`Solcore.Evm.Objects` checks it against the running code and gives the builtins' rules.
-/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word)

/-- A raw data item of a section under its label, with its exact bytes. -/
structure Datum where
  name : String
  offset : Nat
  bytes : List UInt8
  deriving Repr, BEq

/-- An immutable's sites in the order the assembler reports them, each the first of 32 bytes
holding the value big-endian. A key with no sites is known and has none. -/
structure Immutable where
  key : String
  sites : List Nat
  deriving Repr, BEq

/-- A library the linker bound: its decoded identifier `source:Name`, its address and the
first byte of each 20-byte relocation in the section. -/
structure Library where
  name : String
  address : Word
  sites : List Nat
  deriving Repr, BEq

inductive Phase where
  /-- The section's bytes run, followed by any constructor arguments. -/
  | creation
  /-- An installed instance runs: the section's bytes with its immutables' sites patched. -/
  | runtime
  deriving Repr, BEq, DecidableEq

/-- One section of a linked artifact, seen from a frame that runs it. Offsets are relative to
the section, and a patch site to the template's first byte. -/
structure ObjectView where
  phase : Phase
  /-- Path, compiled bytes without constructor arguments, and direct children. -/
  image : CodeImage.Image
  data : List Datum := []
  /-- The direct child whose template `setimmutable` patches. -/
  template : Option String := none
  /-- Each key's sites in the template. -/
  patches : List Immutable := []
  /-- Each key's sites in this section, which `loadimmutable` reads. -/
  immutables : List Immutable := []
  links : List Library := []
  deriving Repr, BEq

end Solcore.Evm
