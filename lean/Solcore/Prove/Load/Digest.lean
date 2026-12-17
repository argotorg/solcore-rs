import Lean.Data.Json

/-! A SAIL document's digest, as the compiler's writer computes it: the SHA-256 of the document
without its `hash` member, written compactly with every object's members in the order of their
names and each string as the writer escapes it (printable ASCII as is; `"`, `\`, newline, return,
tab, backspace and form feed escaped; every other character as `\uXXXX` UTF-16 units, lowercase).
The digest tells a document from one edited or written over after its hash was taken; it is an
integrity check, not authentication: whoever edits a document can state its new digest. -/

set_option autoImplicit false

namespace Solcore.Prove.Load.Digest
open Lean (Json JsonNumber)

/-- SHA-256's round constants. -/
private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def initial : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] private def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message with SHA-256's padding: a one bit, zeros, and the length in bits, big-endian. -/
private def pad (message : ByteArray) : ByteArray := Id.run do
  let length := message.size
  let mut out := message.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0
  let bits := length * 8
  for i in [0:8] do
    out := out.push (bits >>> (8 * (7 - i))).toUInt8
  return out

/-- The message schedule's words `i` to 63, the first `i` in `w`. -/
private def schedule (w : Array UInt32) (i : Nat) : Array UInt32 :=
  if i < 64 then
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    schedule (w.push (w[i - 16]! + s0 + w[i - 7]! + s1)) (i + 1)
  else w
termination_by 64 - i

/-- The block's first 16 words, big-endian, from `offset`. -/
private def words (block : ByteArray) (offset : Nat) (w : Array UInt32) (i : Nat) : Array UInt32 :=
  if i < 16 then
    let o := offset + 4 * i
    words block offset (w.push ((block.get! o).toUInt32 <<< 24 ||| (block.get! (o + 1)).toUInt32 <<< 16 |||
      (block.get! (o + 2)).toUInt32 <<< 8 ||| (block.get! (o + 3)).toUInt32)) (i + 1)
  else w
termination_by 16 - i

/-- Rounds `i` to 63 on the working variables, eight at a time. -/
private def rounds (w : Array UInt32) (i : Nat) (a b c d e f g h : UInt32) : Array UInt32 :=
  if i < 64 then
    let t0 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      roundConstants[i]! + w[i]!
    let u0 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    let d1 := d + t0
    let h1 := t0 + u0
    let t1 := g + (rotr d1 6 ^^^ rotr d1 11 ^^^ rotr d1 25) + ((d1 &&& e) ^^^ (~~~d1 &&& f)) +
      roundConstants[(i + 1)]! + w[(i + 1)]!
    let u1 := (rotr h1 2 ^^^ rotr h1 13 ^^^ rotr h1 22) + ((h1 &&& a) ^^^ (h1 &&& b) ^^^ (a &&& b))
    let c1 := c + t1
    let g1 := t1 + u1
    let t2 := f + (rotr c1 6 ^^^ rotr c1 11 ^^^ rotr c1 25) + ((c1 &&& d1) ^^^ (~~~c1 &&& e)) +
      roundConstants[(i + 2)]! + w[(i + 2)]!
    let u2 := (rotr g1 2 ^^^ rotr g1 13 ^^^ rotr g1 22) + ((g1 &&& h1) ^^^ (g1 &&& a) ^^^ (h1 &&& a))
    let b1 := b + t2
    let f1 := t2 + u2
    let t3 := e + (rotr b1 6 ^^^ rotr b1 11 ^^^ rotr b1 25) + ((b1 &&& c1) ^^^ (~~~b1 &&& d1)) +
      roundConstants[(i + 3)]! + w[(i + 3)]!
    let u3 := (rotr f1 2 ^^^ rotr f1 13 ^^^ rotr f1 22) + ((f1 &&& g1) ^^^ (f1 &&& h1) ^^^ (g1 &&& h1))
    let a1 := a + t3
    let e1 := t3 + u3
    let t4 := d1 + (rotr a1 6 ^^^ rotr a1 11 ^^^ rotr a1 25) + ((a1 &&& b1) ^^^ (~~~a1 &&& c1)) +
      roundConstants[(i + 4)]! + w[(i + 4)]!
    let u4 := (rotr e1 2 ^^^ rotr e1 13 ^^^ rotr e1 22) + ((e1 &&& f1) ^^^ (e1 &&& g1) ^^^ (f1 &&& g1))
    let h2 := h1 + t4
    let d2 := t4 + u4
    let t5 := c1 + (rotr h2 6 ^^^ rotr h2 11 ^^^ rotr h2 25) + ((h2 &&& a1) ^^^ (~~~h2 &&& b1)) +
      roundConstants[(i + 5)]! + w[(i + 5)]!
    let u5 := (rotr d2 2 ^^^ rotr d2 13 ^^^ rotr d2 22) + ((d2 &&& e1) ^^^ (d2 &&& f1) ^^^ (e1 &&& f1))
    let g2 := g1 + t5
    let c2 := t5 + u5
    let t6 := b1 + (rotr g2 6 ^^^ rotr g2 11 ^^^ rotr g2 25) + ((g2 &&& h2) ^^^ (~~~g2 &&& a1)) +
      roundConstants[(i + 6)]! + w[(i + 6)]!
    let u6 := (rotr c2 2 ^^^ rotr c2 13 ^^^ rotr c2 22) + ((c2 &&& d2) ^^^ (c2 &&& e1) ^^^ (d2 &&& e1))
    let f2 := f1 + t6
    let b2 := t6 + u6
    let t7 := a1 + (rotr f2 6 ^^^ rotr f2 11 ^^^ rotr f2 25) + ((f2 &&& g2) ^^^ (~~~f2 &&& h2)) +
      roundConstants[(i + 7)]! + w[(i + 7)]!
    let u7 := (rotr b2 2 ^^^ rotr b2 13 ^^^ rotr b2 22) + ((b2 &&& c2) ^^^ (b2 &&& d2) ^^^ (c2 &&& d2))
    let e2 := e1 + t7
    let a2 := t7 + u7
    rounds w (i + 8) a2 b2 c2 d2 e2 f2 g2 h2
  else #[a, b, c, d, e, f, g, h]
termination_by 64 - i

/-- One 64-byte block at `offset` folded into `state`. -/
private def compress (state : Array UInt32) (block : ByteArray) (offset : Nat) : Array UInt32 :=
  let w := schedule (words block offset (Array.mkEmpty 64) 0) 16
  let v := rounds w 0 state[0]! state[1]! state[2]! state[3]! state[4]! state[5]! state[6]! state[7]!
  #[state[0]! + v[0]!, state[1]! + v[1]!, state[2]! + v[2]!, state[3]! + v[3]!,
    state[4]! + v[4]!, state[5]! + v[5]!, state[6]! + v[6]!, state[7]! + v[7]!]

/-- Each block from `offset` folded into `state`. -/
private def blocks (padded : ByteArray) (state : Array UInt32) (offset : Nat) : Array UInt32 :=
  if offset + 64 ≤ padded.size then blocks padded (compress state padded offset) (offset + 64)
  else state
termination_by padded.size - offset

/-- The SHA-256 of `message`, as 32 bytes. -/
def sha256 (message : ByteArray) : ByteArray := Id.run do
  let state := blocks (pad message) initial 0
  let mut out := ByteArray.emptyWithCapacity 32
  for word in state do
    for j in [0:4] do
      out := out.push (word >>> (8 * (3 - j).toUInt32)).toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- Bytes as lowercase hexadecimal digits. -/
def hex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun s b => (s.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 15))

private def unit (out : String) (u : Nat) : String :=
  let digit := fun (k : Nat) => hexDigit ((u >>> (4 * k)) % 16).toUInt8
  ((((out ++ "\\u").push (digit 3)).push (digit 2)).push (digit 1)).push (digit 0)

/-- `s` as a JSON string, escaped as the writer escapes it. -/
def writeString (out : String) (s : String) : String := Id.run do
  let mut out := out.push '"'
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | '\x08' => out ++ "\\b"
      | '\x0c' => out ++ "\\f"
      | c =>
        if ' ' ≤ c && c ≤ '~' then out.push c
        else if c.toNat < 0x10000 then unit out c.toNat
        else
          let v := c.toNat - 0x10000
          unit (unit out (0xd800 + v / 0x400)) (0xdc00 + v % 0x400)
  return out.push '"'

/-- A number as the writer writes one: an unsigned integer, else Lean's own spelling. -/
private def writeNumber (out : String) (n : JsonNumber) : String :=
  if n.exponent == 0 && n.mantissa ≥ 0 then out ++ toString n.mantissa else out ++ n.toString

/-- `json` written compactly with each object's members ordered by name, nested at most `depth`
deep; anything deeper is written as `null`, so its digest differs from the writer's. -/
def writeNested : Nat → String → Json → String
  | 0, out, _ => out ++ "null"
  | depth + 1, out, json =>
    match json with
    | .null => out ++ "null"
    | .bool b => out ++ (if b then "true" else "false")
    | .num n => writeNumber out n
    | .str s => writeString out s
    | .arr items => Id.run do
      let mut out := out.push '['
      let mut first := true
      for item in items do
        if !first then out := out.push ','
        first := false
        out := writeNested depth out item
      return out.push ']'
    | .obj members => Id.run do
      let mut out := out.push '{'
      let mut first := true
      -- The members of a `Json.obj` are kept ordered by name.
      for (name, value) in members do
        if !first then out := out.push ','
        first := false
        out := writeNested depth (writeString out name ++ ":") value
      return out.push '}'

/-- `json` written compactly with each object's members ordered by name; no document nests near
the bound. -/
def write (out : String) (json : Json) : String := writeNested 100000 out json

/-- `json` written as the writer writes it. Lean's `Json.compress` orders members by name too and
escapes `"`, `\`, newline, return and tab as the writer does; when its text is printable ASCII
without a `\u` escape, it is the writer's text, and it is used. -/
def canonical (json : Json) : String :=
  let compressed := json.compress
  if compressed.all (fun c => ' ' ≤ c && c ≤ '~') && (compressed.splitOn "\\u").length == 1 then
    compressed
  else write "" json

/-- The digest of a document: the SHA-256 of the document without its `hash` member, written as
the writer writes it, in lowercase hexadecimal. -/
def document (json : Json) : String :=
  let body := match json.getObj? with
    | .ok members => Json.obj (members.erase "hash")
    | .error _ => json
  hex (sha256 (canonical body).toUTF8)

end Solcore.Prove.Load.Digest
