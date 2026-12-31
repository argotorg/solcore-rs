import StdProofs.Entry.Prepare
import StdProofs.ABI.Selected
import StdProofs.ABI.Attribs
import StdProofs.ABI.Decoding
import StdProofs.ABIGeneric
import StdProofs.ABI.EncodeAny
import StdProofs.ABI.Canonical
import StdProofs.ABI.ArrayElements
import StdProofs.ABI.ComposeWords

/-! `solcore_prepare_entry C as L` certifies the runtime of the loaded contract `C` (`Entry.lean`'s
`prepareEntry`) and builds each row's ABI codec from the row's own dictionary, the evidence its
`do_exec` call passes (`L.Methods.m.abiDictionary`).

The walk reads the dictionary's arguments' `ABIAttribs` and `ABIDecode` evidence and the result's
`ABIEncode`, and runs std's node command for each implementation it meets: a pair
(`solcore_abi_attribs_pair`, `solcore_abi_decode_pair`) and, as a method's one parameter, a
`TupleValue` of a static tuple (`solcore_abi_attribs_tuple_value`, `solcore_abi_decode_tuple`,
`solcore_abi_tuple_value_decode`), over std's one-word leaves (`uint256`, `address`) and `()`.
A row holding `bool`, `bytes4`, `bytes32` or a width of `std.unsigned` or `std.signed` composes its
pairs, and a `TupleValue` of them, over the reads form of each word's decode node (`ABI/WordReads`).
A pair reads its head through the element view: a pair in a head position is a nested tuple, its
element nodes laid out as `ABITuple` (`solcore_abi_element_pair`, `solcore_abi_decode_element_pair`,
`solcore_abi_encode_element_pair`, given to the pair's command by `head`); in a dynamic row its
argument is `Arg.tuple`, behind its own offset.
Then the row's codec `L.Methods.m.Codec` is `do_exec` at those nodes (`solcore_abi_dispatch`), with:

- `Codec.Arguments.wire`: calldata of the selector and the argument words decodes to the values
  (each checked word clean);
- `Codec.Forward.call`: the prelude's `invoke` passes them to the global callback;
- `Codec.reads` on a row of separate one-word arguments or no arguments. Given the whole head
  and each checked word clean, `do_exec` `Composes` at the values read from calldata, starting
  at byte 4. `Codec.wire` specializes it to the selector and the argument words;
- `Codec.wire`: `do_exec` `Composes` (`ABI/Compose`): it decodes, calls the callback and encodes its
  result: `()` and the one-word types by the word encoders of `ABI/Compose` and `ABI/ComposeWords`,
  and any other result std's encode nodes take (one-word types, `memory<string>`, `memory<bytes>`,
  pairs and `TupleValue`s of them) by the encode nodes `Codec.Encode` (`solcore_abi_encode_pair`,
  `solcore_abi_encode_tuple`, `solcore_abi_encode_tuple_value`) and `abi_encode` at them,
  `Codec.Output` (`ABI/EncodeAny`). The latter gives `storage_final` for every result it encodes
  and `buffer_words` for a static one;
- `Codec.truncated`; on a row of `uint256` and `address` words, `Codec.dirty` when an argument
  passed as is (not in a `TupleValue`) holds an address; on a row over the reads form,
  `Codec.dirty<i>` for each word `i` std's decoder checks, an address included: with the checked
  words before it clean, a word `i` that fails the check reverts with its error.

A row whose arguments hold `memory<string>` or `memory<bytes>` (over `uint256` words, pairs and
`TupleValue`s) is dynamic: its decoder is `Codec.Decode`, whose `canon` reads canonical calldata
(`ABI/Canonical`), and `Codec.wire` takes `canonicalCall sel a` and gives `ComposesAt`, the callback
run from the state decoding leaves; `Codec.holds<k>` says memory there holds the `k`-th bytes at the
pointer its value names, and `Codec.freePtr` where the free pointer is.

`solcore_entry` lifts a method's theorem through `Codec.wire` and, on the rows that have it,
`Codec.reads`. A row the walk does not take gets no codec. `codecGaps` records the implementation
it stops at, and `solcore_entry` reports it. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Command
open Project.Entry (field)
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word)

/-- An `ABIAttribs` dictionary: std's node of a one-word type or `()`, a pair, a `TupleValue`, or a
calldata array of the pair `(a, b)` (`cdArrayHole` until the decoder names its element). -/
private inductive Attr where
  | leaf (node : Name)
  | pair (a b : Attr)
  | tupleValue (content : Attr)
  | cdArray (a b : Attr)
  | cdArrayHole
  deriving BEq, Inhabited

/-- What a one-word argument is on the wire: `uint256`, `address`, `()`, or another one-word type
by its read node (`ABI/WordReads`). -/
private inductive Leaf where
  | uint | address | unit
  | word (node : Name)
  deriving BEq, Inhabited

/-- An `ABIDecode` dictionary at the calldata reader: std's node of a one-word type or `()`, a pair
(with its left part's `ABIAttribs`), or a `TupleValue` (with its content's `ABIAttribs`). -/
private inductive Dec where
  | leaf (node : Name) (kind : Leaf)
  | pair (a b : Dec) (head : Attr)
  | tupleValue (attrs : Attr) (content : Dec)
  /-- A bytes-like value decoded into memory: the node, and `string` or `bytes`. -/
  | bytesLike (node : Name) (elem : Name)
  /-- A calldata array whose element is the pair `(a, b)`, decoded by `elem` behind its head word. -/
  | array (a b : Attr) (elem : Dec)
  deriving Inhabited

/-- The `ABIEncode` dictionary of a result built from `ABI/Encoding`'s leaves (`()`, one-word
types, `memory<string>` and `memory<bytes>`), pairs and `TupleValue`s. -/
private inductive Enc where
  | leaf (node : Name)
  | pair (a b : Enc)
  | tupleValue (content : Enc)
  deriving Inhabited

/-- How a row's result is encoded: by one of `ABI/Compose`'s word encoders (its `encodeInto` node
and encoder), or by an encode node (`ABI/EncodeAny`). -/
private inductive Output where
  | word (encodeInto encoder : Name)
  | node (enc : Enc)
  deriving Inhabited

/-- The widths of `std.unsigned` and `std.signed`: the type, its module, and its labels' prefix. -/
private def widths : List (String × Name × String) :=
  [8, 16, 32, 64, 128].map (fun n => (s!"uint{n}", `Sol.Std.unsigned, s!"U{n}")) ++
  [8, 16, 32, 64, 128, 256].map (fun n => (s!"int{n}", `Sol.Std.signed, s!"I{n}"))

/-- A declaration of `ABI/WordReads` or `ABI/ComposeWords`. -/
private def lawName (s : String) : Name := `Solcore.Prove.StdLaws ++ Name.mkSimple s

private def attribsLeaves : List (Name × Name) :=
  [(`Sol.Std.std.«impl#ABIAttribs<()>», ``UnitAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<uint256>», ``UintAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<address>», ``AddressAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<bool>», ``BoolAttribs.member)] ++
  widths.map fun (t, m, l) => (m ++ Name.mkSimple s!"impl#ABIAttribs<{t}>", lawName s!"{l}Attribs" ++ `member)

/-- std's default `ABIAttribs<t>` at a `Typedef<t, word>`: the `Typedef` impl and `t`'s node. -/
private def typedefLeaves : List (Name × Name) :=
  [(`Sol.Std.std.«impl#Typedef<bytes4,word>», ``Bytes4Attribs.member),
   (`Sol.Std.std.«impl#Typedef<bytes32,word>», ``Bytes32Attribs.member)]

private def decodeLeaves : List (Name × Name × Leaf) :=
  [(`Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>», ``UnitDecode.member, .unit),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>», ``UintDecode.member, .uint),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>», ``AddressDecode.member, .address),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(bool,$0),bool>», ``BoolDecode.member,
     .word (lawName "BoolDecode")),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes4,$0),bytes4>», ``Bytes4Decode.member,
     .word (lawName "Bytes4Decode")),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(bytes32,$0),bytes32>», ``Bytes32Decode.member,
     .word (lawName "Bytes32Decode"))] ++
  widths.map fun (t, m, l) => (m ++ Name.mkSimple s!"impl#ABIDecode<ABIDecoder({t},$0),{t}>",
    lawName s!"{l}Decode" ++ `member, .word (lawName s!"{l}Decode"))

/-- A one-word argument as the reads form takes it: its read node, whether it is bound as a `Bool`,
the word it is sent as over its binder (none: the binder), the value it reads as, the premise a
clean binder takes, std's check on the word and the error it reverts with, the lemma that reads
its word, and its type in std. -/
private structure WordRead where
  node : Name
  flag : Bool := false
  wire : Option Name := none
  value : Name
  clean : Option Name := none
  check : Option (Name × Name) := none
  readLemma : Name := `read_word
  type : String

private def wordReads : List WordRead :=
  [{ node := lawName "UintRead", value := ``uintValue, type := "uint256" },
   { node := lawName "AddressRead", value := ``addressValue, clean := some ``AddressClean,
     check := some (``AddressClean, ``dirtyAddressSelector), type := "address" },
   { node := lawName "BoolDecode", flag := true, wire := some ``flagWord, value := ``Value.bool,
     check := some (``BoolClean, ``dirtyBool), readLemma := `read_flag, type := "bool" },
   { node := lawName "Bytes4Decode", wire := some ``bytes4Wire, value := ``bytes4Value, clean := some ``Bytes4Clean,
     check := some (``Bytes4Padded, ``dirtyBytes4), readLemma := `read_bytes4, type := "bytes4" },
   { node := lawName "Bytes32Decode", value := ``bytes32Value, type := "bytes32" }] ++
  widths.map fun (t, _, l) =>
    let value := if t == "int256" then ``int256Value else lawName s!"{l.decapitalize}Value"
    let clean := if t == "int256" then none else some (lawName s!"{l}Clean")
    { node := lawName s!"{l}Decode", value, clean, check := clean.map (·, ``dirtyInteger), type := t }

/-- The reads form of a leaf: `uint256`'s and `address`'s read nodes, or the leaf's own. -/
private def Leaf.read? : Leaf → Option WordRead
  | .uint => wordReads.find? (·.node == lawName "UintRead")
  | .address => wordReads.find? (·.node == lawName "AddressRead")
  | .word n => wordReads.find? (·.node == n)
  | .unit => none

/-- The decoders of `memory<string>` and `memory<bytes>`: the impl, the node and the element. -/
private def bytesLeaves : List (Name × Name × Name) :=
  [(`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(string),$0),memory(string)>», ``MemoryStringDecode.read, `string),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(memory(bytes),$0),memory(bytes)>», ``MemoryBytesDecode.read, `bytes)]

/-- `memory<t>`'s attributes at a leaf `t`: the impl of `t`'s and the `memory<t>` node. -/
private def memoryLeaves : List (Name × Name) :=
  [(`Sol.Std.std.«impl#ABIAttribs<string>», ``MemoryStringAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<bytes>», ``MemoryBytesAttribs.member)]

/-- The encode nodes of `ABI/Encoding` a result's leaf takes, with their attribs nodes. -/
private def encodeNodes : List (Name × Name × Name) :=
  [(`Sol.Std.std.«impl#ABIEncode<()>», ``UnitEnc.member, ``UnitAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<uint256>», ``UintEnc.member, ``UintAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<address>», ``AddressEnc.member, ``AddressAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<bool>», ``BoolEnc.member, ``BoolAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<memory(string)>», ``MemoryStringEnc.member, ``MemoryStringAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<memory(bytes)>», ``MemoryBytesEnc.member, ``MemoryBytesAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<bytes4>», ``Bytes4Enc.member, ``Bytes4Attribs.member),
   (`Sol.Std.std.«impl#ABIEncode<bytes32>», ``Bytes32Enc.member, ``Bytes32Attribs.member)] ++
  widths.map fun (t, m, l) => (m ++ Name.mkSimple s!"impl#ABIEncode<{t}>", lawName s!"{l}Enc" ++ `member,
    lawName s!"{l}Attribs" ++ `member)

/-- The result's encoders: the impl, its `encodeInto` node, and `ABI/Compose`'s encoder. -/
private def encodeLeaves : List (Name × Name × Name) :=
  [(`Sol.Std.std.«impl#ABIEncode<()>», ``UnitEncodeInto.member, ``unitEncoder),
   (`Sol.Std.std.«impl#ABIEncode<uint256>», ``UintInto.member, ``uintEncoder),
   (`Sol.Std.std.«impl#ABIEncode<bool>», ``BoolInto.member, ``boolEncoder),
   (`Sol.Std.std.«impl#ABIEncode<address>», ``AddressInto.member, ``addressEncoder),
   (`Sol.Std.std.«impl#ABIEncode<bytes4>», ``Bytes4Into.member, ``bytes4Encoder),
   (`Sol.Std.std.«impl#ABIEncode<bytes32>», ``Bytes32Into.member, ``bytes32Encoder)] ++
  widths.map fun (t, m, l) => (m ++ Name.mkSimple s!"impl#ABIEncode<{t}>", lawName s!"{l}Into" ++ `member,
    lawName s!"{if t == "int256" then "int256" else l.decapitalize}Encoder")

/-- A dictionary entry's implementation and its premises' dictionaries. -/
private def implOf (ev : Expr) : MetaM (Name × Array Expr) := do
  let ev ← whnfR ev
  let_expr TraitEvidence.implementation _ impl children := ev | throwError "expected a designated dictionary, got {ev}"
  let_expr ProgramImplId.declaration id := impl | throwError "expected a loaded implementation"
  let some n := id.constName? | throwError "the implementation is not a loaded identity"
  let some cs ← getListLit? children | throwError "expected the implementation's premises"
  return (n.getPrefix, cs)

private abbrev Reading := ExceptT String MetaM

private partial def attrOf (ev : Expr) : Reading Attr := do
  let (n, cs) ← implOf ev
  if let some (_, node) := attribsLeaves.find? (·.1 == n) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIAttribs<$0>#1» && cs.size == 1 then
    let (c, _) ← implOf cs[0]!
    if let some (_, node) := typedefLeaves.find? (·.1 == c) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIAttribs<memory($0)>» && cs.size == 1 then
    let (c, _) ← implOf cs[0]!
    if let some (_, node) := memoryLeaves.find? (·.1 == c) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIAttribs<($0,$1)>» && cs.size == 3 then
    return .pair (← attrOf cs[0]!) (← attrOf cs[1]!)
  if n == `Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>» && cs.size == 1 then
    return .tupleValue (← attrOf cs[0]!)
  if n == `Sol.Std.std.«impl#ABIAttribs<calldata($0)>» && cs.size == 1 then
    let (c, _) ← implOf cs[0]!
    if c == `Sol.Std.std.«impl#ABIAttribs<array($0)>» then return .cdArrayHole
  throwThe String s!"the attributes implementation {n}"

/-- The attributes of the type under an `ABIElementAttribs<ABIElement<t>>` entry: std's default
element (over `t`'s) or a pair's (over the pair's own). -/
private def elemAttrOf (ev : Expr) : Reading Attr := do
  let (n, cs) ← implOf ev
  if (n == `Sol.Std.std.«impl#ABIElementAttribs<ABIElement($0)>» ||
      n == `Sol.Std.std.«impl#ABIElementAttribs<ABIElement(($0,$1))>») && cs.size == 1 then
    return ← attrOf cs[0]!
  throwThe String s!"the element attributes implementation {n}"

/-- A calldata array's attributes, named by the decoder `d` at the same place. -/
private partial def Attr.fill : Attr → Dec → Attr
  | .cdArrayHole, .array a b _ => .cdArray a b
  | .pair x y, .pair dx dy _ => .pair (x.fill dx) (y.fill dy)
  | .tupleValue x, .tupleValue _ c => .tupleValue (x.fill c)
  | x, _ => x

private partial def decOf (ev : Expr) : Reading Dec := do
  let (n, cs) ← implOf ev
  -- A pair's head, through its element decoder: std's default (over the head's decoder) or a
  -- pair's (over the pair's own decoder).
  let elemDecOf (ev : Expr) : Reading Dec := do
    let (n, cs) ← implOf ev
    if n == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement($0),$1),$2>» && cs.size == 1 then
      return ← decOf cs[0]!
    if n == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement(($0,$1)),$2),$3>» && cs.size == 3 then
      return ← decOf cs[2]!
    throwThe String s!"the element decoder implementation {n}"
  if let some (_, node, kind) := decodeLeaves.find? (·.1 == n) then return .leaf node.getPrefix kind
  if let some (_, node, elem) := bytesLeaves.find? (·.1 == n) then return .bytesLike node.getPrefix elem
  if n == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>» && cs.size == 4 then
    let left ← elemDecOf cs[2]!
    return .pair left (← decOf cs[1]!) ((← elemAttrOf cs[3]!).fill left)
  if n == `Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>» && cs.size == 3 then
    let content ← decOf cs[2]!
    return .tupleValue ((← attrOf cs[1]!).fill content) content
  if n == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(calldata(array($0)),CalldataWordReader),calldata(array($1))>»
      && cs.size == 2 then
    let (ea, eas) ← implOf cs[0]!
    let (ed, eds) ← implOf cs[1]!
    unless ea == `Sol.Std.std.«impl#ABIElementAttribs<ABIElement(($0,$1))>» && eas.size == 1 &&
        ed == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABIElement(($0,$1)),$2),$3>» && eds.size == 3 do
      throwThe String "a calldata array whose element is not a pair"
    let .pair a b ← attrOf eas[0]! | throwThe String "a calldata array whose element is not a pair"
    return .array a b (← decOf eds[2]!)
  throwThe String s!"the decoder implementation {n}"

private partial def encOf (ev : Expr) : Reading Enc := do
  let (n, cs) ← implOf ev
  if let some (_, node, _) := encodeNodes.find? (·.1 == n) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIEncode<($0,$1)>» && cs.size == 3 then
    -- The head through its element encoder: std's default (over the head's encoder) or a pair's.
    let (en, ecs) ← implOf cs[0]!
    let head ← if en == `Sol.Std.std.«impl#ABIElementEncode<ABIElement($0),$0>» && ecs.size == 1 then encOf ecs[0]!
      else if en == `Sol.Std.std.«impl#ABIElementEncode<ABIElement(($0,$1)),($0,$1)>» && ecs.size == 2 then encOf ecs[1]!
      else throwThe String s!"the element encoder implementation {en}"
    return .pair head (← encOf cs[2]!)
  if n == `Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>» && cs.size == 2 then
    return .tupleValue (← encOf cs[1]!)
  throwThe String s!"the result encoder implementation {n}"

/-- The attributes an encode node encodes at. -/
private partial def Enc.attr : Enc → Attr
  | .leaf n => .leaf ((encodeNodes.find? (·.2.1.getPrefix == n)).map (·.2.2.getPrefix) |>.getD n)
  | .pair a b => .pair a.attr b.attr
  | .tupleValue c => .tupleValue c.attr

/-- The one-word arguments of a decoder made of pairs, left to right; `none` when it holds
anything else (a `TupleValue`, or `()` inside a pair). -/
private def Dec.words : Dec → Option (Array Leaf)
  | .leaf _ .unit => none
  | .leaf _ k => some #[k]
  | .pair a b _ => do return (← a.words) ++ (← b.words)
  | .tupleValue .. | .bytesLike .. | .array .. => none

/-- A decoder of words over the reads form: `uint256`'s and `address`'s read nodes for their
static ones. -/
private def Dec.reads : Dec → Dec
  | .leaf _ .uint => .leaf (lawName "UintRead") .uint
  | .leaf _ .address => .leaf (lawName "AddressRead") .address
  | .pair a b head => .pair a.reads b.reads head
  | .tupleValue attrs c => .tupleValue attrs c.reads
  | d => d

/-- A right-nested pair of one-word leaves, or one leaf: no tuple inside. -/
private def Dec.flat : Dec → Bool
  | .leaf .. => true
  | .pair (.leaf ..) b _ => b.flat
  | _ => false

/-- A decoder holding a bytes-like value: its arguments are read from their canonical encoding
(`ABI/Canonical`). -/
private def Dec.dynamic : Dec → Bool
  | .bytesLike .. | .array .. => true
  | .leaf .. => false
  | .pair a b _ => a.dynamic || b.dynamic
  | .tupleValue _ c => c.dynamic

/-- What a dynamic row's decoder may hold: `uint256` words, bytes-like values, pairs,
`TupleValue`s of dynamic tuples, and calldata arrays of pairs of those (no array inside). -/
private def Dec.canonical : Dec → Bool
  | .leaf _ .uint | .bytesLike .. => true
  | .leaf .. => false
  | .pair a b _ => a.canonical && b.canonical
  | .tupleValue _ c => c.dynamic && c.canonical
  | .array _ _ e => (e matches .pair ..) && e.canonical && !hasArray e
where
  hasArray : Dec → Bool
    | .array .. => true
    | .pair a b _ => hasArray a || hasArray b
    | .tupleValue _ c => hasArray c
    | _ => false

/-- The `n` parameters of a right-nested pair. -/
private def Dec.params : Dec → Nat → Option (Array Dec)
  | d, 1 => some #[d]
  | .pair a b _, n + 2 => do return #[a] ++ (← b.params (n + 1))
  | _, _ => none

private def Attr.params : Attr → Nat → Option (Array Attr)
  | a, 1 => some #[a]
  | .pair a b, n + 2 => do return #[a] ++ (← b.params (n + 1))
  | _, _ => none

/-- A row's codec, read from its dictionary. -/
private structure Plan where
  arity : Nat
  args : Attr
  dec : Dec
  /-- The one-word arguments, left to right, of the arguments or of the `TupleValue`'s content. -/
  words : Array Leaf
  result : Attr
  output : Output
  /-- Arguments read from their canonical encoding (a bytes-like value among them). -/
  dynamic : Bool
  /-- Arguments composed over the reads form of their words (`ABI/WordReads`): a word other than
  `uint256` and `address` among them. -/
  reads : Bool

private def invokableArity (n : Name) : Option Nat := do
  guard (n.getPrefix == `Sol.Prelude)
  let s := n.getString!
  guard (s.startsWith "invokable")
  (s.drop 9).toString.toNat?

/-- Read the dictionary `[invokable, args' ABIAttribs, result's ABIAttribs, args' ABIDecode,
result's ABIEncode]` of a row's `do_exec` call. -/
private def plan (dict : Expr) : Reading Plan := do
  let some entries ← getListLit? dict | throwThe String "a dictionary that is not a list"
  let #[inv, a, r, d, e] := entries.map (·.appArg!) | throwThe String s!"a dictionary of {entries.size} entries"
  let (invoke, _) ← implOf inv
  let some arity := invokableArity invoke | throwThe String s!"the callback implementation {invoke}"
  let dec ← decOf d
  let args := (← attrOf a).fill dec
  let result ← attrOf r
  let (en, _) ← implOf e
  let output ← match encodeLeaves.find? (·.1 == en) with
    | some (_, into, encoder) => pure (Output.word into.getPrefix encoder)
    | none => pure (Output.node (← encOf e))
  if dec.dynamic then
    unless dec.canonical do
      throwThe String "a dynamic argument list holding other than uint256 words, bytes-like values, \
        pairs, TupleValues of dynamic tuples and calldata arrays of their pairs"
    return Plan.mk arity args dec #[] result output true false
  let words ← match arity, dec with
    | 0, .leaf _ .unit => pure #[]
    | 1, .tupleValue _ content =>
      match content.words with
      | some ws =>
        if ws.any (· matches .word _) && !content.flat then
          throwThe String "a tuple inside a `TupleValue` parameter of one-word types"
        pure ws
      | none => throwThe String "a `TupleValue` parameter whose content is not made of uint256 and address"
    | n, dec => match dec.words, dec.params n with
      | some ws, some ps =>
        if ws.any (· matches .word _) && ps.any (· matches .pair ..) then
          throwThe String s!"a tuple among one-word arguments ({n} parameters)"
        pure ws
      | _, _ => throwThe String s!"arguments other than `bool`, `uint8` to `uint256`, `int8` to `int256`, \
          `address`, `bytes4` and `bytes32` words ({n} parameters)"
  return Plan.mk arity args dec words result output false (words.any (· matches .word _))

/-- Emit an `ABIAttribs` node at `label`, once per row: `cache` holds the nodes already emitted. -/
private partial def emitAttr (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) (a : Attr) :
    CommandElabM Ident := do
  if let .leaf n := a then return mkIdent n
  if let some (_, id) := (← cache.get).find? (·.1 == a) then return id
  match a with
  | .pair x y =>
    let l ← emitAttr cache (field label `Left) x
    let r ← emitAttr cache (field label `Right) y
    if let .pair x1 x2 := x then
      -- A pair head: its element node, laid out as `ABITuple` (as `emitElem`).
      let e := field label `Head
      let f1 ← emitAttr cache (field e `Left) x1
      let f2 ← emitAttr cache (field e `Right) x2
      let tuple := field e `Tuple
      elabCommand (← `(solcore_abi_attribs_tuple $l as $tuple))
      elabCommand (← `(solcore_abi_element_pair $f1 $f2 using $tuple as $e))
      elabCommand (← `(solcore_abi_attribs_pair $l $r head $e as $label))
    else
      elabCommand (← `(solcore_abi_attribs_pair $l $r as $label))
  | .tupleValue c =>
    let inner ← emitAttr cache (field label `Content) c
    let tuple := field label `Tuple
    elabCommand (← `(solcore_abi_attribs_tuple $inner as $tuple))
    elabCommand (← `(solcore_abi_attribs_tuple_value $inner using $tuple as $label))
  | .cdArray a b =>
    let element ← emitAttr cache (field label `Element) (.pair a b)
    let array := field label `Array
    elabCommand (← `(solcore_abi_attribs_array $(field element `type) as $array))
    elabCommand (← `(solcore_abi_attribs_calldata $array as $label))
  | .cdArrayHole => throwError "a calldata array's attributes without its element"
  | .leaf _ => pure ()
  cache.modify (·.push (a, label))
  return label

/-- Emit at `label` the element attribs node of a pair `x` (`ABIElement<(a, b)>`, laid out as
`ABITuple<(a, b)>`): the node, the pair's attribs node and its `ABITuple` node `label.Tuple`. -/
private partial def emitElem (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) (x : Attr) :
    CommandElabM (Ident × Ident × Ident) := do
  let .pair x1 x2 := x | throwError "an element node at a pair"
  let f1 ← emitAttr cache (field label `Left) x1
  let f2 ← emitAttr cache (field label `Right) x2
  let pair ← emitAttr cache (field label `Pair) x
  let tuple := field label `Tuple
  elabCommand (← `(solcore_abi_attribs_tuple $pair as $tuple))
  elabCommand (← `(solcore_abi_element_pair $f1 $f2 using $tuple as $label))
  return (label, pair, tuple)

/-- Emit at `label` the decode nodes of a pair head `d` (its attributes `attrs`): the `ABITuple`
decoder and the element decoder over the head's pair decoder `l`, and the element attribs node. -/
private partial def emitHeadDec (cache : IO.Ref (Array (Attr × Ident))) (label l : Ident) (attrs : Attr) :
    CommandElabM (Ident × Ident) := do
  let .pair a1 a2 := attrs | throwError "a pair head's decoder at a pair"
  let (eh, pair, _) ← emitElem cache (field label `Attribs) attrs
  let f1 ← emitAttr cache (field label `Attribs.Left) a1
  let f2 ← emitAttr cache (field label `Attribs.Right) a2
  let td := field label `Tuple
  elabCommand (← `(solcore_abi_decode_tuple $l from $pair as $td))
  let ed := field label `Element
  elabCommand (← `(solcore_abi_decode_element_pair $l from $f1 $f2 using $td as $ed))
  return (ed, eh)

/-- Emit an encode node at `label`, with its attribs nodes from `cache`. -/
private partial def emitEnc (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) (e : Enc) :
    CommandElabM Ident := do
  match e with
  | .leaf n => return mkIdent n
  | .pair a b =>
    let l ← emitEnc cache (field label `Left) a
    let r ← emitEnc cache (field label `Right) b
    let attrs ← emitAttr cache (field label `Attribs) e.attr
    if let .pair .. := a then
      -- A pair head: its `ABITuple` encoder and element encoder.
      let (eh, _, tuple) ← emitElem cache (field label `Head.Attribs) a.attr
      let te := field label `Head.Tuple
      elabCommand (← `(solcore_abi_encode_tuple $l from $tuple as $te))
      let ee := field label `Head.Element
      elabCommand (← `(solcore_abi_encode_element_pair $l using $te from $eh as $ee))
      elabCommand (← `(solcore_abi_encode_pair $l $r head $ee from $attrs as $label))
    else
      elabCommand (← `(solcore_abi_encode_pair $l $r from $attrs as $label))
    return label
  | .tupleValue c =>
    let inner ← emitEnc cache (field label `Content) c
    -- `emitAttr` names a `TupleValue`'s `ABITuple` node `.Tuple`.
    let attrs ← emitAttr cache (field label `Attribs) e.attr
    let tuple := field label `Tuple
    elabCommand (← `(solcore_abi_encode_tuple $inner from $(field attrs `Tuple) as $tuple))
    elabCommand (← `(solcore_abi_encode_tuple_value $inner using $tuple from $attrs as $label))
    return label

/-- Emit a decoder node made of pairs at `label`. -/
private partial def emitDec (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) : Dec → CommandElabM Ident
  | .leaf n _ => pure (mkIdent n)
  | .pair x y head => do
    let l ← emitDec cache (field label `Left) x
    let r ← emitDec cache (field label `Right) y
    if let .pair .. := x then
      let (ed, eh) ← emitHeadDec cache (field label `Head) l head
      elabCommand (← `(solcore_abi_decode_pair $l $r head $ed using $eh as $label))
    else
      let h ← emitAttr cache (field label `Head) head
      elabCommand (← `(solcore_abi_decode_pair $l $r using $h as $label))
    return label
  | .bytesLike n _ => pure (mkIdent n)
  | .tupleValue attrs content => do
    let a ← emitAttr cache (field label `Attribs) attrs
    let d ← emitDec cache (field label `Content) content
    let tuple := field label `Tuple
    elabCommand (← `(solcore_abi_decode_tuple $d from $a as $tuple))
    elabCommand (← `(solcore_abi_decode_tuple_value $a $d reading $tuple as $label))
    return label
  | .array .. => throwError "a calldata array outside a dynamic row"

/-- The shape of a decoder node made of pairs, as `emitDec` names it. -/
private partial def shapeOf (label : Ident) : Dec → Ident
  | .leaf n _ => mkIdent (n ++ `shape)
  | .pair .. => field label `shape
  | .tupleValue .. | .bytesLike .. | .array .. => field label `shape

/-- The value a decoder made of pairs gives on the words `ws` from `i`, and the proof of
`shape.read h.evm o = some value` from the facts `rs` (one per word, at its offset). -/
private partial def readOf (label : Ident) (ws rs : Array Term) :
    Dec → Nat → CommandElabM (Term × Term × Nat)
  | .leaf _ .uint, i => return (← `(uintValue $(ws[i]!)), rs[i]!, i + 1)
  | .leaf _ .address, i => return (← `(addressValue $(ws[i]!)), rs[i]!, i + 1)
  | .pair a b _, i => do
    let (x, px, j) ← readOf (field label `Left) ws rs a i
    let (y, py, k) ← readOf (field label `Right) ws rs b j
    return (← `(Value.product $x $y), ← `(FlatArgs.read_pair_some $px rfl $py), k)
  | _, _ => throwError "expected a decoder made of pairs of words"

/-- One tactic that runs `ts` in order (`skip` for none). -/
private def seqTac (ts : Array (TSyntax `tactic)) : CommandElabM (TSyntax `tactic) := do
  let some first := ts[0]? | `(tactic| skip)
  ts[1:].foldlM (fun acc t => `(tactic| ($acc:tactic; $t:tactic))) first

private def terms (ids : Array Ident) : Array Term := ids.map fun i => ⟨i.raw⟩

/-- The facts `x_i : wordAt h.evm o = w_i` and `r_i : leaf.read h.evm o = some value` for each word
of a `wire` equation `h.evm.call.calldata = callBytes sel ws`. -/
private def wordFacts (ws cs : Array Ident) (leaves : Array Leaf) : CommandElabM (Array (TSyntax `tactic) × Array Ident) := do
  let mut tactics := #[]
  let mut rs := #[]
  for i in [:ws.size] do
    let w := ws[i]!
    let o := Syntax.mkNumLit (toString (4 + 32 * i))
    let before := ws.extract 0 i
    let after := ws.extract (i + 1) ws.size
    let x := mkIdent (Name.mkSimple s!"x{i}")
    let r := mkIdent (Name.mkSimple s!"r{i}")
    tactics := tactics.push (← `(tactic| have $x : wordAt h.evm $o = $w :=
      argumentWord h.evm sel [$(terms before),*] $w [$(terms after),*] wire (by change $o < Core.wordModulus; decide)))
    match leaves[i]! with
    | .address =>
      tactics := tactics.push (← `(tactic| have $r : AddressDecode.shape.read h.evm $o = some (addressValue $w) := by
        rw [FlatArgs.read_address, $x:ident, ite_eq_left ((addressClean_iff $w).mp $(cs[i]!))]))
    | _ =>
      tactics := tactics.push (← `(tactic| have $r : UintDecode.shape.read h.evm $o = some (uintValue $w) := by
        rw [FlatArgs.read_uint, $x:ident]))
    rs := rs.push r
  return (tactics, rs)

theorem tupleValueRead_ok {ty : TypeSystem.Ty} {rt : DecodeRead} {s : Evm.State} {ptr off : Word} {v : Value}
    {t : Evm.State} (e : rt s ptr off = (.ok v, t)) : tupleValueRead ty rt s ptr off = (.ok (tupleValue ty v), t) := by
  simp only [tupleValueRead, e]

theorem tupleValueRead_error {ty : TypeSystem.Ty} {rt : DecodeRead} {s : Evm.State} {ptr off : Word} {x : Stop}
    {t : Evm.State} (e : rt s ptr off = (.error x, t)) : tupleValueRead ty rt s ptr off = (.error x, t) := by
  simp only [tupleValueRead, e]

/-- The word a one-word argument is sent as, over its binder `w`. -/
private def wireOf (k : Leaf) (w : Ident) : CommandElabM Term := do
  match k.read?.bind (·.wire) with
  | some f => `($(mkIdent f) $w)
  | none => `($w)

/-- The value a one-word argument decodes to, over its binder `w`. -/
private def valueOf (k : Leaf) (w : Term) : CommandElabM Term := do
  match k with
  | .address => `(addressValue $w)
  | .uint => `(uintValue $w)
  | k =>
    let some r := k.read? | throwError "a word the codec does not read"
    `($(mkIdent r.value) $w)

/-- The facts `x_i : wordAt s o = wire_i` for each word of a `wire` equation. -/
private def wireFacts (s : Term) (wires : Array Term) : CommandElabM (Array (TSyntax `tactic)) := do
  let mut tactics := #[]
  for i in [:wires.size] do
    let o := Syntax.mkNumLit (toString (4 + 32 * i))
    let x := mkIdent (Name.mkSimple s!"x{i}")
    tactics := tactics.push (← `(tactic| have $x : wordAt $s $o = $(wires[i]!) :=
      argumentWord $s sel [$(wires.extract 0 i),*] $(wires[i]!) [$(wires.extract (i + 1) wires.size),*] wire
        (by change $o < Core.wordModulus; decide)))
  return tactics

/-- The read of word `i`, with its check when it has one. -/
private def readAt (node : Ident) (i : Nat) (clean : Option Ident) : CommandElabM Term := do
  let o := Syntax.mkNumLit (toString (4 + 32 * i))
  match clean with
  | some c => `($(field node `read_clean) (i := $o) (by decide) $c)
  | none => `($(field node `read_raw) (i := $o) (by decide))

/-- A reads decoder made of pairs over the words from `i`. Each leaf gives the value of its word
from calldata (`head`) or from the wire equation's facts `x_i`. The full head proves the fit. -/
private partial def readsOf (ws : Array Term) (cs : Array Ident) (leaves : Array Leaf) (head : Bool) :
    Dec → Nat → CommandElabM (Term × Term × Term × Nat)
  | .leaf n _, i => do
    let some r := leaves[i]!.read? | throwError "a word the codec does not read"
    let o := Syntax.mkNumLit (toString (4 + 32 * i))
    let x := mkIdent (Name.mkSimple s!"x{i}")
    let node := mkIdent n
    let proof ← if head then readAt node i (r.check.map fun _ => cs[i]!) else do
      let clean := if r.clean.isSome then #[cs[i]!] else #[]
      `($(field node r.readLemma) (i := $o) (by decide) $x $(terms clean)*)
    return (← valueOf leaves[i]! ws[i]!, proof,
      ← `($(field node `fits_at) (i := $o) (by decide) (by omega)), i + 1)
  | .pair a b _, i => do
    let .leaf an _ := a | throwError "a pair head among one-word arguments"
    let (x, ra, fa, j) ← readsOf ws cs leaves head a i
    let (y, rb, fb, k) ← readsOf ws cs leaves head b j
    return (← `(Value.product $x $y), ← `(pairRead_ok_ok $ra $rb),
      ← `(pairFits_of_state $fa (fun _ _ e => $(field (mkIdent an) `ok_state) e) $fb), k)
  | _, _ => throwError "expected a decoder made of pairs of words"

/-- The proof that a reads decoder made of pairs over the words from `i` reverts at its word `j`,
which fails its check (`dirty`), the checked words before it clean (`ks`). -/
private partial def dirtyOf (ks : Array (Option Ident)) (leaves : Array Leaf) (j : Nat) :
    Dec → Nat → CommandElabM Term
  | .leaf n _, i => do
    let o := Syntax.mkNumLit (toString (4 + 32 * i))
    `($(field (mkIdent n) `read_dirty) (i := $o) (by decide) dirty)
  | .pair a b _, i => do
    let .leaf an _ := a | throwError "a pair head among one-word arguments"
    if i == j then return ← `(pairRead_error $(← dirtyOf ks leaves j a i))
    let left ← readAt (mkIdent an) i ks[i]!
    `(pairRead_ok_error $left $(← dirtyOf ks leaves j b (i + 1)))
  | _, _ => throwError "expected a decoder made of pairs of words"

/-- The `List.length` lemmas a `callBytes sel ws` length needs. -/
private def lengthLemmas (n : Nat) : CommandElabM (TSyntax `tactic) :=
  if n == 0 then `(tactic| simp only [List.length_nil]) else `(tactic| simp only [List.length_cons, List.length_nil])

/-- The value a one-word binder takes from calldata. -/
private def headValue (k : Leaf) (s : Term) (i : Nat) : CommandElabM Term := do
  let w ← `(wordAt $s $(Syntax.mkNumLit (toString (4 + 32 * i))))
  let some r := k.read? | throwError "a word the codec does not read"
  if r.flag then `(decide ($w ≠ Word.zero))
  else if r.wire == some ``bytes4Wire then `(($w).shiftRight (Word.ofNatModulo 224))
  else pure w

theorem readCleanAddress {s : Evm.State} {i : Nat} (clean : AddressClean (wordAt s i)) :
    FlatArgs.address.read s i = some (addressValue (wordAt s i)) := by
  rw [FlatArgs.read_address, ite_eq_left ((addressClean_iff _).mp clean)]

/-- The argument of `invoke`, with the last two values paired first. -/
private def pack (values : Array Term) : CommandElabM Term :=
  match values.toList.reverse with
  | [] => `(Value.unit)
  | last :: rest => rest.foldlM (fun acc x => `(Value.product $x $acc)) last

/-- The head theorem at `callBytes sel ws`. Each read gives its binder, and the checks on the
wire follow from those on the binders. -/
private def fromWire (s app : Term) (wires : Array Term) (ws cs : Array Ident) (leaves : Array Leaf) :
    CommandElabM (TSyntax `tactic) := do
  let size := Syntax.mkNumLit (toString (4 + 32 * ws.size))
  let mut facts ← wireFacts s wires
  let mut rules := #[]
  let mut checks := #[]
  for i in [:ws.size] do
    let x := mkIdent (Name.mkSimple s!"x{i}")
    rules := rules.push (← `(Parser.Tactic.simpLemma| $x:ident))
    let some r := leaves[i]!.read? | throwError "a word the codec does not read"
    if r.flag then
      rules := rules.push (← `(Parser.Tactic.simpLemma| toBool_flag $(ws[i]!)))
      checks := checks.push (← `(BoolClean.flag $(ws[i]!)))
    else if r.wire == some ``bytes4Wire then
      rules := rules.push (← `(Parser.Tactic.simpLemma| (Bytes4Clean.wire $(cs[i]!)).2))
      checks := checks.push (← `((Bytes4Clean.wire $(cs[i]!)).1))
    else if r.check.isSome then
      checks := checks.push (← `($(cs[i]!)))
  facts := facts.push (← `(tactic| have bound : $size ≤ (Evm.calldatasize $s).val := by
    rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide))
  facts := facts.push (← `(tactic| have headLaw := $app bound))
  unless rules.isEmpty do
    facts := facts.push (← `(tactic| simp only [$rules,*] at headLaw))
  seqTac (facts.push (← `(tactic| exact headLaw $checks*)))

/-- A dynamic row's arguments as `ABI/Canonical`'s `Arg`, over the binders the codec names. -/
private inductive DynArg where
  | uint (w : Ident)
  | bytes (elem : Term) (b : Ident)
  | pair (a b : DynArg)
  | wrap (ty : Term) (content : DynArg)
  /-- A dynamic tuple in a head position, behind its offset. -/
  | tuple (content : DynArg)
  /-- A calldata array of `elem`: its head words `hs` and tails `ts`; `width` its element node's. -/
  | array (elem : Term) (hs ts : Ident) (width : Term)
  deriving Inhabited

private partial def DynArg.arg : DynArg → CommandElabM Term
  | .uint w => `(Arg.uint $w)
  | .bytes e b => `(Arg.bytesLike $e $b)
  | .pair a b => do `(Arg.pair $(← a.arg) $(← b.arg))
  | .wrap ty c => do `(Arg.wrap $ty (Arg.tuple $(← c.arg)))
  | .tuple c => do `(Arg.tuple $(← c.arg))
  | .array e hs ts _ => `(Arg.array $e $hs $ts)

/-- `Canon` of the node at the argument, from `ABI/Canonical`'s lemmas at the nodes' reads. -/
private partial def DynArg.canon : DynArg → CommandElabM Term
  | .uint w => `(canon_uint $w)
  | .bytes e b => `(canon_bytesLike $e $b)
  | .pair a b => do `(canon_pair $(← a.canon) $(← b.canon) (by first | rfl | decide))
  | .wrap ty c => do `(canon_wrap $ty (canon_tuple $(← c.canon)))
  | .tuple c => do `(canon_tuple $(← c.canon))
  | .array e hs ts width => `(canon_array $e $hs $ts (width := $width) (by first | rfl | decide)
      (fun _ _ _ => rfl) (fun _ _ _ a b c d => ⟨a, b, c, d⟩))

/-- `Arg.headSize` of the argument. -/
private partial def DynArg.headSize : DynArg → Nat
  | .pair a b => a.headSize + b.headSize
  | _ => 32

/-- `Arg.tailSize` of the argument when it does not depend on the values. -/
private partial def DynArg.tailStatic : DynArg → Option Nat
  | .uint _ => some 0
  | .pair a b => do return (← a.tailStatic) + (← b.tailStatic)
  | _ => none

/-- The decoded value with the free pointer at `ptr` and the field list's tails at the calldata
position `pos` (known when nothing dynamic comes before), and the free pointer after it. -/
private partial def DynArg.value (ptr : Term) (pos : Option Nat) : DynArg → CommandElabM (Term × Term)
  | .uint w => return (← `(uintValue $w), ptr)
  | .bytes e b => return (← `(storageRef Sol.Std.std.memory.id $e $ptr),
      ← `(($ptr).add (Word.ofNatModulo (32 + 32 * Evm.StringMemory.slots $b))))
  | .pair a b => do
    let (va, p1) ← a.value ptr pos
    let (vb, p2) ← b.value p1 (do return (← pos) + (← a.tailStatic))
    return (← `(Value.product $va $vb), p2)
  | .wrap ty c => do
    let (vc, p1) ← c.value ptr (pos.map (· + c.headSize))
    return (← `(tupleValue $ty $vc), p1)
  | .tuple c => c.value ptr (pos.map (· + c.headSize))
  | .array e _ _ _ => do
    let some n := pos | throwError "a calldata array after a dynamic argument"
    return (← `(calldataArray $e (Word.ofNatModulo $(Syntax.mkNumLit (toString n)))), ptr)

/-- Each calldata array with the field list's tails at `pos`: its head words and tails, its handle's
position, and the proof of its tail there from the proof `h` of the argument's `Arg.ArraysAt`. -/
private partial def DynArg.arrays (pos : Option Nat) (h : Term) :
    DynArg → CommandElabM (Array (Ident × Ident × Nat × Term))
  | .pair a b => do
    return (← a.arrays pos (← `(($h).1))) ++
      (← b.arrays (do return (← pos) + (← a.tailStatic)) (← `(($h).2)))
  | .wrap _ c | .tuple c => c.arrays (pos.map (· + c.headSize)) h
  | .array _ hs ts _ => do
    let some n := pos | throwError "a calldata array after a dynamic argument"
    return #[(hs, ts, n, h)]
  | _ => return #[]

/-- Each bytes-like leaf with the free pointer at `ptr`: its bytes, its pointer as the decoded value
names it, and the proof of its `HoldsBytes` from the proof `h` of the argument's `Arg.HoldsAt`. -/
private partial def DynArg.leaves (ptr h : Term) : DynArg → CommandElabM (Array (Ident × Term × Term) × Term)
  | .uint _ => return (#[], ptr)
  | .bytes _ b => return (#[(b, ptr, h)],
      ← `(($ptr).add (Word.ofNatModulo (32 + 32 * Evm.StringMemory.slots $b))))
  | .pair a b => do
    let (la, p1) ← a.leaves ptr (← `(($h).1))
    let (lb, p2) ← b.leaves p1 (← `(($h).2))
    return (la ++ lb, p2)
  | .wrap _ c | .tuple c => c.leaves ptr h
  | .array .. => return (#[], ptr)

private def DynArg.params : DynArg → Nat → Option (Array DynArg)
  | d, 1 => some #[d]
  | .pair a b, n + 2 => do return #[a] ++ (← b.params (n + 1))
  | _, _ => none

private def elemTerm : Name → CommandElabM Term
  | `bytes => `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))
  | _ => `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.string))

/-- Name at `label` the type `ty` with nodes' `.type`s and `Ty.nominal` written out: the spelling the
bodies' calls carry, at which a calldata array's nodes are prepared. -/
private def writtenType (label : Ident) (ty : Term) : CommandElabM Unit := liftTermElabM do
  let tyTy := Lean.mkConst ``TypeSystem.Ty
  let e ← Term.elabTermEnsuringType ty tyTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Meta.transform (← instantiateMVars e) (post := fun e => do
    let some c := e.getAppFn.constName? | return .done e
    -- Only at full applications: `transform` visits a head constant alone too.
    if (c == ``TypeSystem.Ty.nominal || c == ``TypeSystem.Ty.applyMany) && e.getAppNumArgs == 2 ||
        c == ``List.foldl && e.getAppNumArgs == 5 then
      return .visit (← Meta.whnfD e)
    if c matches .str _ "type" || c == ``TypeSystem.Ty.string then
      if let some e' ← Meta.delta? e (· == c) then return .visit e'
    return .done e)
  let name := (← getCurrNamespace) ++ label.getId
  Load.addData name tyTy e
  setReducibleAttribute name

/-- Emit a dynamic row's decoder node at `label` and its argument: words `w_i`, bytes `bs_j`, and
calldata arrays' head words `hs_k` and tails `ts_k`. -/
private partial def emitDyn (cache : IO.Ref (Array (Attr × Ident))) (ws bs : IO.Ref (Array Ident))
    (arrs : IO.Ref (Array (Ident × Ident))) (label : Ident) : Dec → CommandElabM (Ident × DynArg)
  | .leaf n .uint => do
    let w := mkIdent (Name.mkSimple s!"w{(← ws.get).size}")
    ws.modify (·.push w)
    return (mkIdent n, .uint w)
  | .bytesLike n elem => do
    let b := mkIdent (Name.mkSimple s!"bs{(← bs.get).size}")
    bs.modify (·.push b)
    return (mkIdent n, .bytes (← elemTerm elem) b)
  | .pair x y head => do
    let (l, ax) ← emitDyn cache ws bs arrs (field label `Left) x
    let (r, ay) ← emitDyn cache ws bs arrs (field label `Right) y
    if let .pair .. := x then
      -- A pair head is a nested tuple: behind its own offset when dynamic (`Arg.tuple`).
      unless x.dynamic do throwError "a static tuple head in a row with dynamic arguments"
      let (ed, eh) ← emitHeadDec cache (field label `Head) l head
      elabCommand (← `(solcore_abi_decode_pair $l $r head $ed using $eh as $label))
      return (label, .pair (.tuple ax) ay)
    else
      let h ← emitAttr cache (field label `Head) head
      elabCommand (← `(solcore_abi_decode_pair $l $r using $h as $label))
      return (label, .pair ax ay)
  | .tupleValue attrs content => do
    let a ← emitAttr cache (field label `Attribs) attrs
    let (d, ac) ← emitDyn cache ws bs arrs (field label `Content) content
    let tuple := field label `Tuple
    elabCommand (← `(solcore_abi_decode_tuple $d from $a as $tuple))
    elabCommand (← `(solcore_abi_decode_tuple_value $a $d reading $tuple as $label))
    return (label, .wrap (← `($(field d `type))) ac)
  | .array a b elem => do
    -- The element `(a, b)` laid out as `ABITuple<(a, b)>`: its attributes, its decode node, and the
    -- array's decode at them (`ABI/ArrayElements`).
    let fa ← emitAttr cache (field label `Element.Left) a
    let fb ← emitAttr cache (field label `Element.Right) b
    let pair ← emitAttr cache (field label `Element.Attribs) (.pair a b)
    let tupleAttrs := field label `Element.TupleAttribs
    elabCommand (← `(solcore_abi_attribs_tuple $pair as $tupleAttrs))
    let E := field label `Element.Head
    elabCommand (← `(solcore_abi_element_pair $fa $fb using $tupleAttrs as $E))
    let pd ← emitDec cache (field label `Element.Pair) elem
    let td := field label `Element.Tuple
    elabCommand (← `(solcore_abi_decode_tuple $pd from $pair as $td))
    let ED := field label `Element
    elabCommand (← `(solcore_abi_decode_element_pair $pd from $fa $fb using $td as $ED))
    let tyId := field label `Element.Ty
    writtenType tyId (← `($(field pair `type)))
    let ty ← `($tyId)
    let L := field label `Array
    elabCommand (← `(solcore_calldata_array_decode $ty => $ty attribs $E element $ED as $L))
    let k := (← arrs.get).size
    let hs := mkIdent (Name.mkSimple s!"hs{k}")
    let ts := mkIdent (Name.mkSimple s!"ts{k}")
    arrs.modify (·.push (hs, ts))
    return (field L `Decode, .array ty hs ts (← `($(field E `width))))
  | _ => throwError "a dynamic row's decoder holds other than uint256 words, bytes-like values, pairs and TupleValues"

/-- A dynamic row's binders: words, then bytes; a calldata array's head words a `List Word`. -/
private def dynBinders (ws bs : Array Ident) (arrs : Array (Ident × Ident)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ×
      Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let wB ← ws.mapM fun w => if arrs.any (·.1 == w) then `(bracketedBinder| ($w : List Word))
    else `(bracketedBinder| ($w : Word))
  let bB ← bs.mapM fun b => `(bracketedBinder| ($b : Evm.Bytes))
  return (wB, bB)

/-- The one-word arguments of each row with a codec over them (not a `TupleValue`'s, nor a dynamic
row's), by the row's name: each word's type in std, and std's check on it with the error it reverts
with. `solcore_entry_rejects` reads it. -/
initialize codecWords : SimpleScopedEnvExtension (Name × Array (String × Option (Name × Name)))
    (NameMap (Array (String × Option (Name × Name)))) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun m (row, ws) => m.insert row ws }

/-- Build the codec of the row `method` (`L.Methods.m`) from its dictionary, or record why not. -/
def entryCodec (method : Ident) : CommandElabM Unit := do
  let row := (← getCurrNamespace) ++ method.getId
  let dictName ← liftTermElabM <| realizeGlobalConstNoOverload (field method `abiDictionary)
  let some dict := (← getEnv).find? dictName |>.bind (·.value?) | throwError "no dictionary for {row}"
  let some (plan : Plan) ← liftTermElabM do
      match ← (plan dict).run with
      | .ok plan => pure (some plan)
      | .error why => codecGaps.add (row, why); pure none
    | return
  let C := field method `Codec
  let cache ← IO.mkRef #[]
  let ws := (List.range plan.words.size).toArray.map fun i => mkIdent (Name.mkSimple s!"w{i}")
  let cs := (List.range plan.words.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
  -- A `bool` is bound as a `Bool`, and sent as `flagWord b`; a `bytes4` as `bytes4Wire w`.
  let wBinders ← (ws.zip plan.words).mapM fun (w, k) =>
    if (k.read?.map (·.flag)).getD false then `(bracketedBinder| ($w : Bool)) else `(bracketedBinder| ($w : Word))
  let wires ← (ws.zip plan.words).mapM fun (w, k) => wireOf k w
  let cleans ← (ws.zip cs |>.zip plan.words).filterMapM fun ((w, c), k) => do
    match k.read?.bind (·.clean) with
    | some clean => return some (← `(bracketedBinder| ($c : $(mkIdent clean) $w)))
    | none => return none
  let cleanArgs := (cs.zip plan.words).filterMap fun (c, k) => (k.read?.bind (·.clean)).map fun _ => c
  let args ← emitAttr cache (field C `Attribs) plan.args
  let result ← emitAttr cache (field C `Attribs.Result) plan.result
  let resultTy := field result `type
  -- The arguments' decoder, `abi_decode` at offset 4 and its law on words, and the callback's values.
  let dyn ← IO.mkRef (none : Option (Ident × DynArg × Array Ident × Array Ident × Array (Ident × Ident)))
  let sId := mkIdent `s
  let full := mkIdent `full
  let size := Syntax.mkNumLit (toString (4 + 32 * ws.size))
  -- A tuple among several parameters contributes more words than parameters.
  let separate := !plan.dynamic && !(plan.dec matches .tupleValue ..) && plan.arity == ws.size
  let indices := (List.range ws.size).toArray
  let checks := plan.words.map fun k => k.read?.bind (·.check)
  let ks := indices.map fun i => mkIdent (Name.mkSimple s!"clean{i}")
  let headChecks ← indices.filterMapM fun i => do
    let some (check, _) := checks[i]! | return none
    let o := Syntax.mkNumLit (toString (4 + 32 * i))
    return some (← `(bracketedBinder| ($(ks[i]!) : $(mkIdent check) (wordAt $sId $o))))
  let headArgs := indices.filterMap fun i => checks[i]!.map fun _ => ks[i]!
  let raw ← indices.mapM fun i => headValue plan.words[i]! sId i
  let (decoder, flat) ← if plan.dynamic then do
      let wsR ← IO.mkRef #[]
      let bsR ← IO.mkRef #[]
      let asR ← IO.mkRef #[]
      let (decoder, d) ← emitDyn cache wsR bsR asR (field C `Decode) plan.dec
      let das ← asR.get
      -- A calldata array's head words go with the words, its tails with the bytes.
      let dws := (← wsR.get) ++ das.map (·.1)
      let dbs := (← bsR.get) ++ das.map (·.2)
      elabCommand (← `(solcore_abi_arguments $decoder as $(field C `Arguments)))
      let (wB, bB) ← dynBinders dws dbs das
      elabCommand (← `(theorem $(field decoder `canon) $wB* $bB* :
          Canon $(field decoder `read) $(field decoder `fits) $(← d.arg) := $(← d.canon)))
      dyn.set (some (decoder, d, dws, dbs, das))
      let some params := d.params plan.arity | throwError "expected {plan.arity} parameters"
      let mut values := #[]
      let mut ptr ← `(freePtr $sId)
      -- The field list's tails start after its heads, 4 bytes into calldata.
      let mut pos : Option Nat := some (4 + d.headSize)
      for q in params do
        let (v, next) ← q.value ptr pos
        values := values.push v
        ptr := next
        pos := do return (← pos) + (← q.tailStatic)
      pure (decoder, values)
    else match plan.dec with
    | .tupleValue attrs content => do
      if plan.reads then
        -- Over the reads form: `TupleValue`'s read wraps its content's, decoded in place.
        let content := content.reads
        let decoder ← emitDec cache (field C `Decode) (.tupleValue attrs content)
        let inner := match content with
          | .leaf n _ => mkIdent n
          | _ => field decoder `Content
        let A := field C `Arguments
        elabCommand (← `(solcore_abi_arguments $decoder as $A))
        let facts ← wireFacts (← `(h.evm)) wires
        let (v, read, fits, _) ← readsOf (terms ws) cs plan.words false content 0
        let value ← `(tupleValue $(field inner `type) $v)
        let n := Syntax.mkNumLit (toString (4 + 32 * ws.size))
        elabCommand (← `(theorem $(field A `wire) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
            (h : Heap) (sel : Word) $wBinders* (wire : h.evm.call.calldata = callBytes sel [$wires,*]) $cleans* :
            CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
              [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok $value) h.evm := by
          $(← seqTac facts):tactic
          have bound : $n ≤ (Evm.calldatasize h.evm).val := by
            rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide
          have read : $(field decoder `read) h.evm (Word.ofNatModulo 4) Word.zero = (.ok $value, h.evm) :=
            tupleValueRead_ok $read
          have fits : $(field decoder `fits) h.evm (Word.ofNatModulo 4) Word.zero := $fits
          simpa only [read] using $(field A `reads) ext args rdr h fits))
        pure (decoder, #[value])
      else
      let a ← emitAttr cache (field C `Attribs.Content) attrs
      let d ← emitDec cache (field C `Decode.Content) content
      let inline := field C `Decode.Inline
      let decoder := field C `Decode
      elabCommand (← `(solcore_abi_decode_tuple $d from $a as $inline))
      elabCommand (← `(solcore_abi_tuple_value_decode $a $d as $decoder))
      elabCommand (← `(solcore_data $(field decoder `member) : TraitEvidence :=
        implEvidence Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».signature
          [$(field a `type), calldataReaderTy] [readerMember, $(field a `member), $(field d `member)]))
      elabCommand (← `(abbrev $(field decoder `shape) := $(shapeOf (field C `Decode.Content) content)))
      let A := field C `Arguments
      elabCommand (← `(solcore_prepare Sol.Std.std.abi_decode.definition as $A
        at [calldataBytesTy, calldataReaderTy, $(field args `type), $(field args `type)]
        with evidenceDictionary [getReaderMember, $(field decoder `member)]))
      let (facts, rs) ← wordFacts ws cs plan.words
      let (v, read, _) ← readOf (field C `Decode.Content) (terms ws) (terms rs) content 0
      let value ← `(tupleValue $(field a `type) $v)
      elabCommand (← `(theorem $(field A `wire) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
          (h : Heap) (sel : Word) $wBinders* (wire : h.evm.call.calldata = callBytes sel [$(terms ws),*]) $cleans* :
          CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
            [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok $value) h.evm := by
        $(← seqTac facts):tactic
        have bound : (Word.ofNatModulo 4).val + Word.zero.val + ($(field inline `shape)).width ≤
            (Evm.calldatasize h.evm).val := by
          rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide
        have val : ($(field inline `shape)).read h.evm ((Word.ofNatModulo 4).val + Word.zero.val) = some $v := $read
        have tuple (cells : List Cell) := $(field inline `model) ext (Word.ofNatModulo 4) Word.zero ⟨cells, h.evm⟩ bound
        simp only [val, decodedResult, decodedState, Option.isSome, ite_true] at tuple
        have dec (cells : List Cell) := $(field decoder `law) ext (Word.ofNatModulo 4) Word.zero _ ⟨cells, h.evm⟩ h.evm tuple
        rw [applyFunction_of_instance ($(field A `instance_eq) p ext)]
        simp only [decoderValue, calldataReader, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons,
          List.foldl_nil] at dec
        solcore_run $A:ident [calldataAt]))
      pure (decoder, #[value])
    | dec => do
      let dec := if plan.reads then dec.reads else dec
      let decoder ← emitDec cache (field C `Decode) dec
      if plan.arity == 0 then pure (decoder, #[]) else
      let A := field C `Arguments
      elabCommand (← `(solcore_abi_arguments $decoder as $A))
      if separate then
        let (v, proof) ← if plan.reads then do
            let (v, read, fits, _) ← readsOf raw ks plan.words true dec 0
            pure (v, ← `(tactic| (
              have read : $(field decoder `read) $sId (Word.ofNatModulo 4) Word.zero = (.ok $v, $sId) := $read
              have fits : $(field decoder `fits) $sId (Word.ofNatModulo 4) Word.zero := $fits
              simpa only [read] using $(field A `reads) ext args rdr ⟨cells, $sId⟩ fits)))
          else do
            let rs ← indices.mapM fun i => do
              let o := Syntax.mkNumLit (toString (4 + 32 * i))
              if plan.words[i]! == .address then `(readCleanAddress $(ks[i]!)) else `(FlatArgs.read_uint $sId $o)
            let (v, read, _) ← readOf (field C `Decode) raw rs dec 0
            pure (v, ← `(tactic| (
              have val : ($(field decoder `shape)).read $sId 4 = some $v := $read
              simpa only [val, decodedResult, decodedState, Option.isSome, ite_true]
                using $(field A `law) ext args rdr ⟨cells, $sId⟩ $full)))
        elabCommand (← `(theorem $(field A `head) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
            ($sId : Evm.State) (cells : List Cell) ($full : $size ≤ (Evm.calldatasize $sId).val) $headChecks* :
            CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
              [calldataAt (Word.ofNatModulo 4), args, rdr]) ⟨cells, $sId⟩ (.ok $v) $sId := by
          $proof:tactic))
        let values ← indices.mapM fun i => valueOf plan.words[i]! (terms ws)[i]!
        let app ← `($(field A `head) ext args rdr h.evm h.cells)
        elabCommand (← `(theorem $(field A `wire) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
            (h : Heap) (sel : Word) $wBinders* (wire : h.evm.call.calldata = callBytes sel [$wires,*]) $cleans* :
            CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
              [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok $(← pack values)) h.evm := by
          $(← fromWire (← `(h.evm)) app wires ws cs plan.words):tactic))
        pure (decoder, values)
      else
      let (facts, rs) ← wordFacts ws cs plan.words
      let (v, read, _) ← readOf (field C `Decode) (terms ws) (terms rs) dec 0
      elabCommand (← `(theorem $(field A `wire) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
          (h : Heap) (sel : Word) $wBinders* (wire : h.evm.call.calldata = callBytes sel [$(terms ws),*]) $cleans* :
          CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
            [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok $v) h.evm := by
        $(← seqTac facts):tactic
        have val : ($(shapeOf (field C `Decode) dec)).read h.evm 4 = some $v := $read
        have bound : 4 + ($(shapeOf (field C `Decode) dec)).width ≤ (Evm.calldatasize h.evm).val := by
          rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide
        simpa only [val, decodedResult, decodedState, Option.isSome, ite_true]
          using $(field A `law) ext args rdr h bound))
      let some params := dec.params plan.arity | throwError "expected {plan.arity} parameters"
      let mut values := #[]
      let mut i := 0
      for d in params do
        let (x, _, j) ← readOf (field C `Decode) (terms ws) (terms ws) d i
        values := values.push x
        i := j
      pure (decoder, values)
  -- The prelude's `invoke` at the row's types, which passes the values to the callback.
  let some paramAttrs := (if plan.arity == 0 then some #[] else plan.args.params plan.arity)
    | throwError "expected {plan.arity} parameters in the arguments' attributes"
  let paramTypes ← paramAttrs.mapM fun a => do
    let id ← emitAttr cache (field C `Attribs) a
    `($(field id `type))
  let types := paramTypes.push (← `($resultTy))
  let invokable := `Sol.Prelude ++ Name.mkSimple s!"invokable{plan.arity}"
  let F := field C `Forward
  elabCommand (← `(solcore_prepare $(mkIdent (invokable ++ `invoke.definition)) as $F in Sol.Std.program
    at [$types,*]))
  let xs := (List.range plan.arity).toArray.map fun i => mkIdent (Name.mkSimple s!"v{i}")
  let xBinders ← xs.mapM fun x => `(bracketedBinder| ($x : Value))
  let packed ← pack (terms xs)
  elabCommand (← `(theorem $(field F `call) {p : Program} (ext : Sol.Std.program.Extends p) (fn : GlobalFunction)
      $xBinders* (s : Evm.State) (post : Except Stop Value → Heap → Prop) {saved : List Cell}
      (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [$(terms xs),*]) s post) :
      CallFrom saved (invokeBody p ($(field F `body) p) [] [.global fn, $packed]) s post := by
    intro cells prior
    solcore_run $F:ident
    solcore_obtain_call cb preserving prior as ⟨r, k, eqn, post⟩
    rw [eqn]
    cases r <;> exact ⟨_,_,rfl,post⟩))
  -- `do_exec` at the nodes, its reverts, and its `wire` law.
  -- The result's encoder: a word encoder, or an encode node and `abi_encode` at it (`C.Output`).
  let (into, encoder) ← match plan.output with
    | .word into encoder => pure (mkIdent into, mkIdent encoder)
    | .node enc => do
      let node ← emitEnc cache (field C `Encode) enc
      elabCommand (← `(solcore_abi_encode_result $node as $(field C `Output)))
      pure (node, field C `Output.encoder)
  elabCommand (← `(solcore_abi_dispatch $args $decoder returning $result $into
    via $(mkIdent (invokable ++ `signature)) at [$types,*] as $C))
  if plan.arity > 0 && plan.words.contains Leaf.address && !(plan.dec matches .tupleValue ..) && !plan.reads then
    elabCommand (← `(solcore_abi_dispatch_dirty $C $(field C `Arguments) $decoder $args))
  -- Over the reads form: `dirty<j>` for each checked word `j`.
  if plan.reads then
    let (dec, wrap) := match plan.dec.reads with
      | .tupleValue _ content => (content, true)
      | dec => (dec, false)
    let ks := indices.map fun i => checks[i]!.map fun _ => ks[i]!
    let (_, _, fits, _) ← readsOf (terms ws) cs plan.words false dec 0
    for j in [:ws.size] do
      let some (check, error) := checks[j]! | continue
      let earlier ← (List.range j).toArray.filterMapM fun i => do
        let some (c, _) := checks[i]! | return none
        let o := Syntax.mkNumLit (toString (4 + 32 * i))
        return some (← `(bracketedBinder| ($(ks[i]!.get!) : $(mkIdent c) (wordAt h.evm $o))))
      let o := Syntax.mkNumLit (toString (4 + 32 * j))
      let d := mkIdent error
      elabCommand (← `(@[solcore_law] theorem $(field C (Name.mkSimple s!"dirty{j}")) {p : Program}
          (ext : Sol.Std.program.Extends p) (argProxy retProxy fn : Value) (h : Heap)
          (bound : $size ≤ (Evm.calldatasize h.evm).val) $earlier* (dirty : ¬ $(mkIdent check) (wordAt h.evm $o)) :
          CallOutcome (applyFunction p $(field C `instantiation) $(field C `evidence) [argProxy, retProxy, fn]) h
            (selectorFault $d) (selectorState $d h.evm) := by
        have size : (($(field args `width)).add (Word.ofNatModulo 4)).val = $size := by decide
        have enough : Evm.calldatasize h.evm ≥ ($(field args `width)).add (Word.ofNatModulo 4) := by
          change _ ≤ (Evm.calldatasize h.evm).val
          rw [size]
          exact bound
        have read : $(field decoder `read) h.evm (Word.ofNatModulo 4) Word.zero =
            (selectorFault $d, selectorState $d h.evm) :=
          $(← if wrap then do `(tupleValueRead_error $(← dirtyOf ks plan.words j dec 0))
            else dirtyOf ks plan.words j dec 0)
        have fits : $(field decoder `fits) h.evm (Word.ofNatModulo 4) Word.zero := $fits
        have decoded (proxy reader : Value) (cells : List Cell) :=
          $(field C `Arguments.reads) ext proxy reader ⟨cells, h.evm⟩ fits
        simp only [read] at decoded
        solcore_run $C:ident [enough, calldataAt_constructed, guardedResult, guardedState]))
  let holes ← xs.mapM fun _ => `(_)
  -- `solcore_entry` passes the program by name, `(p := …)`.
  let pId := mkIdent `p
  if let some (dDec, d, dws, dbs, das) ← dyn.get then
    -- A dynamic row: canonical calldata decodes to the arguments, in memory from the free pointer,
    -- and the callback runs from the state decoding leaves.
    let arg ← d.arg
    let (wB, bB) ← dynBinders dws dbs das
    -- `holds<k>`: memory after decoding holds the `k`-th bytes-like argument where its value points.
    let atAll ← `(canon_holds_at ($(field dDec `canon) $(terms dws)* $(terms dbs)*) $sId sel wire short above room
        (by simp [Arg.Clean]))
    let (leaves, _) ← d.leaves (← `(freePtr $sId)) atAll
    -- `freePtr`: decoding moves the free pointer past the bytes-like arguments.
    elabCommand (← `(theorem $(field C `freePtr) ($sId : Evm.State) (sel : Word) $wB* $bB*
        (wire : ($sId).call.calldata = canonicalCall sel $arg)
        (short : ($sId).call.calldata.length < Core.wordModulus) (above : 96 ≤ (freePtr $sId).val)
        (room : (freePtr $sId).val + Arg.alloc $arg < Core.wordModulus) :
        (freePtr ($(field dDec `read) $sId (Word.ofNatModulo 4) Word.zero).2).val = (freePtr $sId).val + Arg.alloc $arg :=
      (canon_call ($(field dDec `canon) $(terms dws)* $(terms dbs)*) $sId sel wire short above room
        (by simp [Arg.Clean])).2.2.2.1))
    for (b, ptr, proof) in leaves, k in [0:leaves.size] do
      elabCommand (← `(theorem $(field C (Name.mkSimple s!"holds{k}")) ($sId : Evm.State) (sel : Word) $wB* $bB*
          (wire : ($sId).call.calldata = canonicalCall sel $arg)
          (short : ($sId).call.calldata.length < Core.wordModulus) (above : 96 ≤ (freePtr $sId).val)
          (room : (freePtr $sId).val + Arg.alloc $arg < Core.wordModulus) :
          HoldsBytes ($(field dDec `read) $sId (Word.ofNatModulo 4) Word.zero).2.memory ($ptr).val $b := $proof))
    -- `holds<k>` after them: calldata holds the `k`-th calldata array's tail where its handle points.
    let arrays ← d.arrays (some (4 + d.headSize))
      (← `(canon_arrays ($(field dDec `canon) $(terms dws)* $(terms dbs)*) $sId sel wire short above room
        (by simp [Arg.Clean])))
    for (hs, ts, n, proof) in arrays, k in [leaves.size:leaves.size + arrays.size] do
      elabCommand (← `(theorem $(field C (Name.mkSimple s!"holds{k}")) ($sId : Evm.State) (sel : Word) $wB* $bB*
          (wire : ($sId).call.calldata = canonicalCall sel $arg)
          (short : ($sId).call.calldata.length < Core.wordModulus) (above : 96 ≤ (freePtr $sId).val)
          (room : (freePtr $sId).val + Arg.alloc $arg < Core.wordModulus) :
          ArrayAt ($(field dDec `read) $sId (Word.ofNatModulo 4) Word.zero).2.call.calldata
            (Word.ofNatModulo $(Syntax.mkNumLit (toString n))) $hs $ts :=
        arrayAt_of $proof (by
          rw [(canon_call ($(field dDec `canon) $(terms dws)* $(terms dbs)*) $sId sel wire short above room
            (by simp [Arg.Clean])).2.2.1]
          exact short)))
    elabCommand (← `(theorem $(field C `wire) {$pId : Program} (ext : Sol.Std.program.Extends $pId) (fn : GlobalFunction)
        (args rets : Value) ($sId : Evm.State) (sel : Word) $wB* $bB*
        (wire : ($sId).call.calldata = canonicalCall sel $arg)
        (short : ($sId).call.calldata.length < Core.wordModulus) (above : 96 ≤ (freePtr $sId).val)
        (room : (freePtr $sId).val + Arg.alloc $arg < Core.wordModulus) :
        ComposesAt $pId ($(field C `body) $pId) $(field C `evidence) [args, rets] fn [$flat,*] $sId
          ($(field dDec `read) $sId (Word.ofNatModulo 4) Word.zero).2 ($encoder $pId) := by
      intro saved post method cells prior
      obtain ⟨fits, ok, -⟩ := canon_call ($(field dDec `canon) $(terms dws)* $(terms dbs)*) $sId sel wire short above room
        (by simp [Arg.Clean])
      have decoded (arg r : Value) (cells : List Cell) := $(field C `Arguments.reads) ext arg r ⟨cells, $sId⟩ fits
      simp only [ok, Arg.value, Arg.ptrAfter, Arg.headSize, Arg.tailSize] at decoded
      have forward := $(field F `call) ext fn $holes* _ _ method
      have enough : Evm.calldatasize $sId ≥ ($(field args `width)).add (Word.ofNatModulo 4) := by
        have hs := Arg.headSize_le_encode $arg
        have hw : (($(field args `width)).add (Word.ofNatModulo 4)).val = Arg.headSize $arg + 4 := by
          simp only [Arg.headSize]; decide
        show _ ≤ (Evm.calldatasize $sId).val
        rw [hw, canonical_size wire short]; omega
      solcore_run $C:ident [enough, calldataAt_constructed, guardedResult, guardedState]
      solcore_obtain_call forward preserving prior as ⟨result, k, applied, next⟩
      rw [applied]
      cases next with
      | stopped stop k done => exact ⟨_,_,rfl,done⟩
      | returned value k bytes final buffer done =>
        obtain ⟨ptr, mid, encoded, fit, finish⟩ := buffer
        rcases k with ⟨cs,t⟩
        simp only [$encoder:ident] at encoded
        have len (cells : List Cell) := memoryBytes_len ext ptr ⟨cells,mid⟩ fit
        have ret (cells : List Cell) := return_law ext (ptr.add (Word.ofNatModulo 32))
          (Evm.readWord mid.memory ptr.val) ⟨cells,grow mid (ptr.val + 32)⟩
        simp only [finish] at ret
        solcore_step $C in $pId
        exact ⟨_,_,⟨rfl,rfl⟩,done _⟩))
  else
    let (name, inputs, values, decoded, enough) ← if separate then do
        let inputs := #[← `(bracketedBinder| ($full : $size ≤ (Evm.calldatasize $sId).val))] ++ headChecks
        let values ← indices.mapM fun i => valueOf plan.words[i]! raw[i]!
        -- The run's `simp` set rewrites a flag's `decide (w ≠ Word.zero)`. As a variable the flag
        -- stays in the form the callback takes.
        let flags ← indices.filterMapM fun i => do
          let some r := plan.words[i]!.read? | return none
          unless r.flag do return none
          return some (← `(tactic| generalize $(raw[i]!) = $(mkIdent (Name.mkSimple s!"flag{i}")) at *))
        let decoded ← if plan.arity == 0 then `(tactic| skip) else
          seqTac (#[← `(tactic| have decoded (arg r : Value) (cells : List Cell) :=
            $(field C `Arguments.head) ext arg r $sId cells $full $(terms headArgs)*)] ++ flags)
        let enough ← `(tactic| (
          have width : (($(field args `width)).add (Word.ofNatModulo 4)).val = $size := by decide
          change _ ≤ (Evm.calldatasize $sId).val
          rw [width]
          exact $full))
        pure (field C `reads, inputs, values, decoded, enough)
      else do
        let inputs := #[← `(bracketedBinder| (sel : Word))] ++ wBinders ++
          #[← `(bracketedBinder| (wire : ($sId).call.calldata = callBytes sel [$wires,*]))] ++ cleans
        let decoded ← `(tactic| have decoded (arg r : Value) (cells : List Cell) :=
          $(field C `Arguments.wire) ext arg r ⟨cells, $sId⟩ sel $(terms ws)* wire $(terms cleanArgs)*)
        let enough ← `(tactic| (rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide))
        pure (field C `wire, inputs, flat, decoded, enough)
    elabCommand (← `(theorem $name {$pId : Program} (ext : Sol.Std.program.Extends $pId) (fn : GlobalFunction)
        (args rets : Value) ($sId : Evm.State) $inputs* :
        Composes $pId ($(field C `body) $pId) $(field C `evidence) [args, rets] fn [$values,*] $sId ($encoder $pId) := by
      intro saved post method cells prior
      $decoded:tactic
      have forward := $(field F `call) ext fn $holes* $sId _ method
      have enough : Evm.calldatasize $sId ≥ ($(field args `width)).add (Word.ofNatModulo 4) := by
        $enough:tactic
      solcore_run $C:ident [enough, calldataAt_constructed, guardedResult, guardedState]
      solcore_obtain_call forward preserving prior as ⟨result, k, applied, next⟩
      rw [applied]
      cases next with
      | stopped stop k done => exact ⟨_,_,rfl,done⟩
      | returned value k bytes final buffer done =>
        obtain ⟨ptr, mid, encoded, fit, finish⟩ := buffer
        rcases k with ⟨cs,t⟩
        simp only [$encoder:ident] at encoded
        have len (cells : List Cell) := memoryBytes_len ext ptr ⟨cells,mid⟩ fit
        have ret (cells : List Cell) := return_law ext (ptr.add (Word.ofNatModulo 32))
          (Evm.readWord mid.memory ptr.val) ⟨cells,grow mid (ptr.val + 32)⟩
        simp only [finish] at ret
        solcore_step $C in $pId
        exact ⟨_,_,⟨rfl,rfl⟩,done _⟩))
    if separate then
      let app ← `($(field C `reads) ext fn args rets s)
      elabCommand (← `(theorem $(field C `wire) {$pId : Program} (ext : Sol.Std.program.Extends $pId) (fn : GlobalFunction)
          (args rets : Value) (s : Evm.State) (sel : Word) $wBinders* (wire : s.call.calldata = callBytes sel [$wires,*])
          $cleans* :
          Composes $pId ($(field C `body) $pId) $(field C `evidence) [args, rets] fn [$flat,*] s ($encoder $pId) := by
        $(← fromWire (← `(s)) app wires ws cs plan.words):tactic))
  unless plan.dynamic || plan.dec matches .tupleValue .. do
    codecWords.add (row, plan.words.map fun k =>
      ((k.read?.map (·.type)).getD "()", k.read?.bind (·.check)))
  -- The codec is the row's: its dictionary is the one the row's `do_exec` call passes.
  liftTermElabM do
    let ev ← realizeGlobalConstNoOverload (field C `evidence)
    unless ← isDefEq (mkConst dictName) (mkConst ev) do
      throwError "the codec built for {row} has a dictionary other than the row's"

/-- Certify the runtime of a loaded contract and build its rows' codecs. -/
elab "solcore_prepare_entry " contract:ident " as " label:ident : command => do
  for method in ← prepareEntry contract label do
    entryCodec method

solcore_law_command "solcore_prepare_entry" for Sol.Std
  "dispatch.impl#ExecMethod<Fallback($0,(),(),$1)>.exec",
  "dispatch.impl#ExecMethod<Method($0,NonPayable,$1,$2,$3)>.exec",
  "dispatch.impl#ExecMethod<Method($0,Payable,$1,$2,$3)>.exec",
  "dispatch.impl#RunContract<Contract($0,$1)>.exec", "dispatch.impl#RunDispatch<($0,$1)>.go",
  "dispatch.impl#RunDispatch<()>.go", "dispatch.impl#RunDispatch<Method($0,$1,$2,$3,$4)>.go",
  "dispatch.selector_matches"

end Solcore.Prove.StdLaws.Entry
