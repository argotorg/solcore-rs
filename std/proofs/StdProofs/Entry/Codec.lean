import StdProofs.Entry.Prepare
import StdProofs.ABI.Selected
import StdProofs.ABI.Attribs
import StdProofs.ABI.Decoding
import StdProofs.ABIGeneric
import StdProofs.ABI.EncodeAny

/-! `solcore_prepare_entry C as L` certifies the runtime of the loaded contract `C` (`Entry.lean`'s
`prepareEntry`) and builds each row's ABI codec from the row's own dictionary, the evidence its
`do_exec` call passes (`L.Methods.m.abiDictionary`).

The walk reads the dictionary's arguments' `ABIAttribs` and `ABIDecode` evidence and the result's
`ABIEncode`, and runs std's node command for each implementation it meets: a pair
(`solcore_abi_attribs_pair`, `solcore_abi_decode_pair`) and, as a method's one parameter, a
`TupleValue` of a static tuple (`solcore_abi_attribs_tuple_value`, `solcore_abi_decode_tuple`,
`solcore_abi_tuple_value_decode`), over std's one-word leaves (`uint256`, `address`) and `()`.
Then the row's codec `L.Methods.m.Codec` is `do_exec` at those nodes (`solcore_abi_dispatch`), with:

- `Codec.Arguments.wire`: calldata of the selector and the argument words decodes to the values
  (an address's word clean);
- `Codec.Forward.call`: the prelude's `invoke` passes them to the global callback;
- `Codec.wire`: `do_exec` `Composes` (`ABI/Compose`): it decodes, calls the callback and encodes
  its result: `()`, `bool`, `uint256` and `address` by `ABI/Compose`'s word encoders, and any other
  result std's encode nodes take (one-word types, `memory<string>`, `memory<bytes>`, pairs and
  `TupleValue`s of them) by the encode nodes `Codec.Encode` (`solcore_abi_encode_pair`,
  `solcore_abi_encode_tuple`, `solcore_abi_encode_tuple_value`) and `abi_encode` at them,
  `Codec.Output` (`ABI/EncodeAny`);
- `Codec.truncated`, and `Codec.dirty` when an argument passed as is (not in a `TupleValue`) holds
  an address.

`solcore_entry` lifts a method's theorem through `Codec.wire`. A row the walk does not take gets no
codec; `codecGaps` records the implementation it stopped at, and `solcore_entry` reports it. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Command
open Project.Entry (field)
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word)

/-- An `ABIAttribs` dictionary: std's node of a one-word type or `()`, a pair, or a `TupleValue`. -/
private inductive Attr where
  | leaf (node : Name)
  | pair (a b : Attr)
  | tupleValue (content : Attr)
  deriving BEq, Inhabited

/-- What a one-word argument is on the wire. -/
private inductive Leaf where
  | uint | address | unit
  deriving BEq, Inhabited

/-- An `ABIDecode` dictionary at the calldata reader: std's node of a one-word type or `()`, a pair
(with its left part's `ABIAttribs`), or a `TupleValue` (with its content's `ABIAttribs`). -/
private inductive Dec where
  | leaf (node : Name) (kind : Leaf)
  | pair (a b : Dec) (head : Attr)
  | tupleValue (attrs : Attr) (content : Dec)
  deriving Inhabited

/-- A result's `ABIEncode` dictionary that is not one word: an encode node of `ABI/Encoding` (a
one-word type, `memory<string>` or `memory<bytes>`), a pair, or a `TupleValue`. -/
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

private def attribsLeaves : List (Name × Name) :=
  [(`Sol.Std.std.«impl#ABIAttribs<()>», ``UnitAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<uint256>», ``UintAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<address>», ``AddressAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<bool>», ``BoolAttribs.member)]

private def decodeLeaves : List (Name × Name × Leaf) :=
  [(`Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>», ``UnitDecode.member, .unit),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>», ``UintDecode.member, .uint),
   (`Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>», ``AddressDecode.member, .address)]

/-- `memory<t>`'s attributes at a leaf `t`: the impl of `t`'s and the `memory<t>` node. -/
private def memoryLeaves : List (Name × Name) :=
  [(`Sol.Std.std.«impl#ABIAttribs<string>», ``MemoryStringAttribs.member),
   (`Sol.Std.std.«impl#ABIAttribs<bytes>», ``MemoryBytesAttribs.member)]

/-- The encode nodes of `ABI/Encoding` a result's leaf takes, with their attribs nodes. -/
private def encodeNodes : List (Name × Name × Name) :=
  [(`Sol.Std.std.«impl#ABIEncode<uint256>», ``UintEnc.member, ``UintAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<address>», ``AddressEnc.member, ``AddressAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<bool>», ``BoolEnc.member, ``BoolAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<memory(string)>», ``MemoryStringEnc.member, ``MemoryStringAttribs.member),
   (`Sol.Std.std.«impl#ABIEncode<memory(bytes)>», ``MemoryBytesEnc.member, ``MemoryBytesAttribs.member)]

/-- The result's encoders: the impl, its `encodeInto` node, and `ABI/Compose`'s encoder. -/
private def encodeLeaves : List (Name × Name × Name) :=
  [(`Sol.Std.std.«impl#ABIEncode<()>», ``UnitEncodeInto.member, ``unitEncoder),
   (`Sol.Std.std.«impl#ABIEncode<uint256>», ``UintInto.member, ``uintEncoder),
   (`Sol.Std.std.«impl#ABIEncode<bool>», ``BoolInto.member, ``boolEncoder),
   (`Sol.Std.std.«impl#ABIEncode<address>», ``AddressInto.member, ``addressEncoder)]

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
  if n == `Sol.Std.std.«impl#ABIAttribs<memory($0)>» && cs.size == 1 then
    let (c, _) ← implOf cs[0]!
    if let some (_, node) := memoryLeaves.find? (·.1 == c) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIAttribs<($0,$1)>» && cs.size == 2 then
    return .pair (← attrOf cs[0]!) (← attrOf cs[1]!)
  if n == `Sol.Std.dispatch.«impl#ABIAttribs<TupleValue($0)>» && cs.size == 1 then
    return .tupleValue (← attrOf cs[0]!)
  throwThe String s!"the attributes implementation {n}"

private partial def decOf (ev : Expr) : Reading Dec := do
  let (n, cs) ← implOf ev
  if let some (_, node, kind) := decodeLeaves.find? (·.1 == n) then return .leaf node.getPrefix kind
  if n == `Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>» && cs.size == 4 then
    return .pair (← decOf cs[2]!) (← decOf cs[1]!) (← attrOf cs[3]!)
  if n == `Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>» && cs.size == 3 then
    return .tupleValue (← attrOf cs[1]!) (← decOf cs[2]!)
  throwThe String s!"the decoder implementation {n}"

private partial def encOf (ev : Expr) : Reading Enc := do
  let (n, cs) ← implOf ev
  if let some (_, node, _) := encodeNodes.find? (·.1 == n) then return .leaf node.getPrefix
  if n == `Sol.Std.std.«impl#ABIEncode<($0,$1)>» && cs.size == 3 then
    return .pair (← encOf cs[1]!) (← encOf cs[2]!)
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
  | .tupleValue .. => none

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
  let args ← attrOf a
  let dec ← decOf d
  let result ← attrOf r
  let (en, _) ← implOf e
  let output ← match encodeLeaves.find? (·.1 == en) with
    | some (_, into, encoder) => pure (Output.word into.getPrefix encoder)
    | none => pure (Output.node (← encOf e))
  let words ← match arity, dec with
    | 0, .leaf _ .unit => pure #[]
    | 1, .tupleValue _ content =>
      match content.words with
      | some ws => pure ws
      | none => throwThe String "a `TupleValue` parameter whose content is not made of uint256 and address"
    | n, dec => match dec.words, dec.params n with
      | some ws, some _ => pure ws
      | _, _ => throwThe String s!"arguments other than uint256 and address words ({n} parameters)"
  return Plan.mk arity args dec words result output

/-- Emit an `ABIAttribs` node at `label`, once per row: `cache` holds the nodes already emitted. -/
private partial def emitAttr (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) (a : Attr) :
    CommandElabM Ident := do
  if let .leaf n := a then return mkIdent n
  if let some (_, id) := (← cache.get).find? (·.1 == a) then return id
  match a with
  | .pair x y =>
    let l ← emitAttr cache (field label `Left) x
    let r ← emitAttr cache (field label `Right) y
    elabCommand (← `(solcore_abi_attribs_pair $l $r as $label))
  | .tupleValue c =>
    let inner ← emitAttr cache (field label `Content) c
    let tuple := field label `Tuple
    elabCommand (← `(solcore_abi_attribs_tuple $inner as $tuple))
    elabCommand (← `(solcore_abi_attribs_tuple_value $inner using $tuple as $label))
  | .leaf _ => pure ()
  cache.modify (·.push (a, label))
  return label

/-- Emit an encode node at `label`, with its attribs nodes from `cache`. -/
private partial def emitEnc (cache : IO.Ref (Array (Attr × Ident))) (label : Ident) (e : Enc) :
    CommandElabM Ident := do
  match e with
  | .leaf n => return mkIdent n
  | .pair a b =>
    let l ← emitEnc cache (field label `Left) a
    let r ← emitEnc cache (field label `Right) b
    let attrs ← emitAttr cache (field label `Attribs) e.attr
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
    let h ← emitAttr cache (field label `Head) head
    elabCommand (← `(solcore_abi_decode_pair $l $r using $h as $label))
    return label
  | .tupleValue .. => throwError "a TupleValue decoder inside a pair"

/-- The shape of a decoder node made of pairs, as `emitDec` names it. -/
private partial def shapeOf (label : Ident) : Dec → Ident
  | .leaf n _ => mkIdent (n ++ `shape)
  | .pair .. => field label `shape
  | .tupleValue .. => field label `shape

/-- The value a decoder made of pairs gives on the words `ws` from `i`, and the proof of
`shape.read h.evm o = some value` from the facts `rs` (one per word, at its offset). -/
private partial def readOf (label : Ident) (ws rs : Array Ident) :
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
        rw [FlatArgs.read_address, $x:ident, if_pos ((addressClean_iff $w).mp $(cs[i]!))]))
    | _ =>
      tactics := tactics.push (← `(tactic| have $r : UintDecode.shape.read h.evm $o = some (uintValue $w) := by
        rw [FlatArgs.read_uint, $x:ident]))
    rs := rs.push r
  return (tactics, rs)

/-- The `List.length` lemmas a `callBytes sel ws` length needs. -/
private def lengthLemmas (n : Nat) : CommandElabM (TSyntax `tactic) :=
  if n == 0 then `(tactic| simp only [List.length_nil]) else `(tactic| simp only [List.length_cons, List.length_nil])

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
  let wBinders ← ws.mapM fun w => `(bracketedBinder| ($w : Word))
  let cleans ← (ws.zip cs |>.zip plan.words).filterMapM fun ((w, c), k) => do
    if k == Leaf.address then return some (← `(bracketedBinder| ($c : AddressClean $w))) else return none
  let cleanArgs := (cs.zip plan.words).filterMap fun (c, k) => if k == Leaf.address then some c else none
  let args ← emitAttr cache (field C `Attribs) plan.args
  let result ← emitAttr cache (field C `Attribs.Result) plan.result
  let resultTy := field result `type
  -- The arguments' decoder, `abi_decode` at offset 4 and its law on words, and the callback's values.
  let (decoder, flat) ← match plan.dec with
    | .tupleValue attrs content => do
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
      let (v, read, _) ← readOf (field C `Decode.Content) ws rs content 0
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
        simp only [val, decodedResult, decodedState, Option.isSome, if_true] at tuple
        have dec (cells : List Cell) := $(field decoder `law) ext (Word.ofNatModulo 4) Word.zero _ ⟨cells, h.evm⟩ h.evm tuple
        rw [applyFunction_of_instance ($(field A `instance_eq) p ext)]
        simp only [decoderValue, calldataReader, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons,
          List.foldl_nil] at dec
        solcore_run $A:ident [calldataAt]))
      pure (decoder, #[value])
    | dec => do
      let decoder ← emitDec cache (field C `Decode) dec
      if plan.arity == 0 then pure (decoder, #[]) else
      let A := field C `Arguments
      elabCommand (← `(solcore_abi_arguments $decoder as $A))
      let (facts, rs) ← wordFacts ws cs plan.words
      let (v, read, _) ← readOf (field C `Decode) ws rs dec 0
      elabCommand (← `(theorem $(field A `wire) {p : Program} (ext : Sol.Std.program.Extends p) (args rdr : Value)
          (h : Heap) (sel : Word) $wBinders* (wire : h.evm.call.calldata = callBytes sel [$(terms ws),*]) $cleans* :
          CallOutcome (applyFunction p $(field A `instantiation) $(field A `evidence)
            [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok $v) h.evm := by
        $(← seqTac facts):tactic
        have val : ($(shapeOf (field C `Decode) dec)).read h.evm 4 = some $v := $read
        have bound : 4 + ($(shapeOf (field C `Decode) dec)).width ≤ (Evm.calldatasize h.evm).val := by
          rw [calldataSize_wire wire]; $(← lengthLemmas ws.size):tactic; decide
        simpa only [val, decodedResult, decodedState, Option.isSome, if_true]
          using $(field A `law) ext args rdr h bound))
      let some params := dec.params plan.arity | throwError "expected {plan.arity} parameters"
      let mut values := #[]
      let mut i := 0
      for d in params do
        let (x, _, j) ← readOf (field C `Decode) ws ws d i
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
  let packed ← match (terms xs).toList.reverse with
    | [] => `(Value.unit)
    | last :: rest => rest.foldlM (fun acc x => `(Value.product $x $acc)) last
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
  if plan.arity > 0 && plan.words.contains Leaf.address && !(plan.dec matches .tupleValue ..) then
    elabCommand (← `(solcore_abi_dispatch_dirty $C $(field C `Arguments) $decoder $args))
  let holes ← xs.mapM fun _ => `(_)
  let decoded ← if plan.arity == 0 then pure #[] else
    pure #[← `(tactic| have decoded (arg r : Value) (cells : List Cell) :=
      $(field C `Arguments.wire) ext arg r ⟨cells, s⟩ sel $(terms ws)* wire $(terms cleanArgs)*)]
  -- `solcore_entry` passes the program by name, `(p := …)`.
  let pId := mkIdent `p
  elabCommand (← `(theorem $(field C `wire) {$pId : Program} (ext : Sol.Std.program.Extends $pId) (fn : GlobalFunction)
      (args rets : Value) (s : Evm.State) (sel : Word) $wBinders* (wire : s.call.calldata = callBytes sel [$(terms ws),*])
      $cleans* :
      Composes $pId ($(field C `body) $pId) $(field C `evidence) [args, rets] fn [$flat,*] s ($encoder $pId) := by
    intro saved post method cells prior
    $(← seqTac decoded):tactic
    have forward := $(field F `call) ext fn $holes* s _ method
    have enough : Evm.calldatasize s ≥ ($(field args `width)).add (Word.ofNatModulo 4) := by
      rw [calldataSize_wire wire]
      $(← lengthLemmas ws.size):tactic
      decide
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
  -- The codec is the row's: its dictionary is the one the row's `do_exec` call passes.
  liftTermElabM do
    let ev ← realizeGlobalConstNoOverload (field C `evidence)
    unless ← isDefEq (mkConst dictName) (mkConst ev) do
      throwError "the codec built for {row} has a dictionary other than the row's"

/-- Certify the runtime of a loaded contract and build its rows' codecs. -/
elab "solcore_prepare_entry " contract:ident " as " label:ident : command => do
  for method in ← prepareEntry contract label do
    entryCodec method

end Solcore.Prove.StdLaws.Entry
