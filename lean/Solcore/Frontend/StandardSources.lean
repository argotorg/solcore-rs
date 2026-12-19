import Solcore.Frontend.RustHull.Semantics.Digests
import Solcore.Frontend.StandardSourceDigests
import Solcore.Workspace.Syntax

/-!
# Std's integer modules as source

Std mode's input: std's integer modules, read from a std root and checked against their SHA-256 at
the pin (`upstreamStandardSourceDigests`, which `scripts/standard-modules.py` generates), before std
mode loads them (`StandardReach.loadProgramWith`). The digest is `RustHull.Sha256Semantics`'s
compression over the message padded to whole blocks (FIPS 180-4, 5.1.1 and 6.2).
-/

set_option autoImplicit false

namespace Solcore.Frontend.StandardSources

open Core

/-- Std's integer modules, by path under the std root, in load order. -/
def integerModulePaths : List String := upstreamStandardSourceDigests.map (·.1)

/-- The message padded to whole 64-byte blocks: the marker byte, then zeros until 56 bytes past a
block boundary, then the 64-bit big-endian bit length. -/
def padded (bytes : ByteArray) : List UInt8 :=
  let length := bytes.size
  let bits := 8 * length
  bytes.toList ++ [0x80] ++ List.replicate ((119 - length % 64) % 64) 0 ++
    (List.range 8).map fun index => UInt8.ofNat (bits / 2 ^ (8 * (7 - index)) % 256)

/-- The list in pieces of `size`, the last one shorter; `fuel` bounds the pieces. -/
private def pieces {α : Type} (size : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, items =>
      if items.isEmpty then [] else items.take size :: pieces size fuel (items.drop size)

/-- A 64-byte block's sixteen big-endian 32-bit words. -/
def blockWords (block : List UInt8) : List Word :=
  (pieces 4 block.length block).map fun quad =>
    Word.ofNatModulo (quad.foldl (fun value byte => value * 256 + byte.toNat) 0)

/-- The SHA-256 of a byte string, as the 256-bit word of its eight chaining words. -/
def sha256 (bytes : ByteArray) : Word :=
  let message := padded bytes
  RustHull.Sha256Semantics.digest ((pieces 64 message.length message).foldl
    (fun state block => RustHull.Sha256Semantics.compress state (blockWords block))
    RustHull.Sha256Semantics.initial)

/-- A word as its 64 lowercase hexadecimal digits. -/
def hex (word : Word) : String :=
  String.ofList ((List.range 64).map fun index => Nat.digitChar (word.val / 16 ^ (63 - index) % 16))

/-- Why a std root is not std at the pin. -/
inductive Error where
  /-- One of std's integer modules is not under the root. -/
  | missing (path : String)
  /-- A module's SHA-256 is not the pin's. -/
  | digestMismatch (path expected actual : String)
  /-- A module is not UTF-8 text. -/
  | notUtf8 (path : String)
  deriving Repr, BEq

/-- Std's integer modules, each read from a std root as bytes and checked against its digest at the
pin, as the sources std mode loads, in load order. -/
def verify (files : List (String × ByteArray)) : Except Error (List Workspace.RawSourceFile) :=
  upstreamStandardSourceDigests.mapM fun (path, expected) => do
    let some (_, bytes) := files.find? (·.1 == path) | throw (.missing path)
    let actual := hex (sha256 bytes)
    unless actual == expected do throw (.digestMismatch path expected actual)
    match String.fromUTF8? bytes with
    | some content => pure { path, content }
    | none => throw (.notUtf8 path)

end Solcore.Frontend.StandardSources
