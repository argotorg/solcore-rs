import Solcore.Frontend.Internal.Sha256

/-!
# The SHA-256 of source bytes

A source file's SHA-256, as a word and as hexadecimal text: the identity a loaded library and a
SAIL document give their sources. The digest is `Sha256`'s compression over the message padded to
whole blocks (FIPS 180-4, 5.1.1 and 6.2).
-/

set_option autoImplicit false

namespace Solcore.Frontend.SourceDigest

open Core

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
  Sha256.digest ((pieces 64 message.length message).foldl
    (fun state block => Sha256.compress state (blockWords block))
    Sha256.initial)

/-- A word as its 64 lowercase hexadecimal digits. -/
def hex (word : Word) : String :=
  String.ofList ((List.range 64).map fun index => Nat.digitChar (word.val / 16 ^ (63 - index) % 16))

end Solcore.Frontend.SourceDigest
