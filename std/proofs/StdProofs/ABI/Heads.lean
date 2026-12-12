import StdProofs.Derive
import StdProofs.Dispatch
import Solcore.Prove.Project.Entry.Prepare

/-! `ABIAttribs` nodes: a type's head width and staticness, as data and laws.

A node `L` names its source type `L.type`, its evidence `L.member`, its head width `L.width` and its
staticness `L.static`; `L.Head.law` and `L.Static.law` give the impl's `headSize` and `isStatic`.
`abiAttribsNode` builds a node at an impl prepared at its children's types and dictionaries.

This file holds the nodes of `()`, `uint256`, `address` and `bool`, the pair command
`solcore_abi_attribs_pair`, and the two pairs the selected codecs take; `ABI/Attribs` holds the
other nodes. `()`'s `headSize` is `Dispatch`'s `unitHead_law` and `bool`'s `isStatic` is `ABI`'s
`bool_static_law`, so those two nodes leave out that law.

`solcore_abi_word_head impl as L` gives a one-word type's `L.member`, `L.width` and `headSize` law
`L.law` only; `Widths` uses it for the narrow integers. The `*Head` names of `uint256`, `address`,
`bool`, `()` and the two pairs are deprecated aliases of their nodes'. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)
open Solcore.Prove.Project.Entry (field)

/-- `stx` with the macro scopes erased from the identifiers rooted at a name in `names` (`h` and
`h.evm`): a generated theorem's binders of those names keep their written names, so a caller can
pass them by name. -/
def plainBinders (names : List Name) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun
    | .ident info raw n pre =>
      if names.contains n.eraseMacroScopes.getRoot then .ident info raw n.eraseMacroScopes pre else .ident info raw n pre
    | s => s

/-- The node `label` at the impl `impl` (`Sol.Std.<module>.«impl#ABIAttribs<…>»`), prepared at
`types` with the dictionary `children`: its data, and the laws of `headSize` (unless `head` is
false) and `isStatic` (unless `static?` is false). The laws state `L.width` and `L.static`; a `leaf`'s
laws state the terms `width` and `static` themselves and name their argument `proxy`. -/
def abiAttribsNode (label impl : Ident) (type types children width static : Term)
    (head : Bool := true) (static? : Bool := true) (leaf : Bool := false) : CommandElabM Unit := do
  elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $type))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := discharge $(field impl `signature) $types $children))
  elabCommand (← `(abbrev $(field label `width) : Word := $width))
  elabCommand (← `(abbrev $(field label `static) : Bool := $static))
  let (width, static) := if leaf then (width, static) else (field label `width, field label `static)
  let plain := if leaf then plainBinders [`proxy] else id
  if head then
    elabCommand <| plain (← `(solcore_derive $(field impl `headSize.definition) as $(field label `Head) at $types
      with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.word $width)) leaving id))
  if static? then
    elabCommand <| plain (← `(solcore_derive $(field impl `isStatic.definition) as $(field label `Static) at $types
      with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.bool $static)) leaving id))

/-- A pair: the heads side by side, static when both are. -/
elab "solcore_abi_attribs_pair " a:ident b:ident " as " label:ident : command => do
  abiAttribsNode label (mkIdent `Sol.Std.std.«impl#ABIAttribs<($0,$1)>»)
    (← `(TypeSystem.Ty.product $(field a `type) $(field b `type)))
    (← `([$(field a `type), $(field b `type)])) (← `([$(field a `member), $(field b `member)]))
    (← `(($(field a `width)).add $(field b `width))) (← `($(field a `static) && $(field b `static)))

/-- A one-word type's evidence `L.member`, head width `L.width` (32) and `headSize` law `L.law`. -/
elab "solcore_abi_word_head " impl:ident " as " label:ident : command => do
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := discharge $(field impl `signature) [] []))
  elabCommand (← `(abbrev $(field label `width) : Word := Word.ofNatModulo 32))
  elabCommand (← `(solcore_derive $(field impl `headSize.definition) as $label
    | (proxy : Value) => [proxy] yields (.ok (.word $(field label `width))) leaving id))

run_cmd do
  let w32 ← `(Word.ofNatModulo 32)
  abiAttribsNode (mkIdent `UnitAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<()>») (← `(TypeSystem.Ty.unit))
    (← `([])) (← `([])) (← `(Word.zero)) (← `(true)) (head := false) (leaf := true)
  abiAttribsNode (mkIdent `UintAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<uint256>») (← `(uintTy))
    (← `([])) (← `([])) w32 (← `(true)) (leaf := true)
  abiAttribsNode (mkIdent `AddressAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<address>») (← `(addressTy))
    (← `([])) (← `([])) w32 (← `(true)) (leaf := true)
  abiAttribsNode (mkIdent `BoolAttribs) (mkIdent `Sol.Std.std.«impl#ABIAttribs<bool>») (← `(TypeSystem.Ty.bool))
    (← `([])) (← `([])) w32 (← `(true)) (static? := false) (leaf := true)

solcore_abi_attribs_pair AddressAttribs UintAttribs as AddressUintAttribs
solcore_abi_attribs_pair AddressAttribs AddressUintAttribs as AddressAddressUintAttribs

/-! The earlier names, kept until std's callers move. -/

@[deprecated UnitAttribs.member (since := "2026-12-12")] noncomputable abbrev UnitHead.member := UnitAttribs.member
@[deprecated UnitAttribs.width (since := "2026-12-12")] abbrev UnitHead.width := UnitAttribs.width
@[deprecated UintAttribs.member (since := "2026-12-12")] noncomputable abbrev UintHead.member := UintAttribs.member
@[deprecated UintAttribs.width (since := "2026-12-12")] abbrev UintHead.width := UintAttribs.width
@[deprecated UintAttribs.Head.law (since := "2026-12-12")]
theorem UintHead.law : type_of% @UintAttribs.Head.law := @UintAttribs.Head.law
@[deprecated AddressAttribs.member (since := "2026-12-12")] noncomputable abbrev AddressHead.member := AddressAttribs.member
@[deprecated AddressAttribs.width (since := "2026-12-12")] abbrev AddressHead.width := AddressAttribs.width
@[deprecated AddressAttribs.Head.law (since := "2026-12-12")]
theorem AddressHead.law : type_of% @AddressAttribs.Head.law := @AddressAttribs.Head.law
@[deprecated BoolAttribs.member (since := "2026-12-12")] noncomputable abbrev BoolHead.member := BoolAttribs.member
@[deprecated BoolAttribs.width (since := "2026-12-12")] abbrev BoolHead.width := BoolAttribs.width
@[deprecated BoolAttribs.Head.law (since := "2026-12-12")]
theorem BoolHead.law : type_of% @BoolAttribs.Head.law := @BoolAttribs.Head.law
@[deprecated AddressUintAttribs.member (since := "2026-12-12")]
noncomputable abbrev AddressUintHead.member := AddressUintAttribs.member
@[deprecated AddressUintAttribs.width (since := "2026-12-12")]
abbrev AddressUintHead.width := AddressUintAttribs.width
@[deprecated AddressUintAttribs.Head.law (since := "2026-12-12")]
theorem AddressUintHead.law : type_of% @AddressUintAttribs.Head.law := @AddressUintAttribs.Head.law
@[deprecated AddressAddressUintAttribs.member (since := "2026-12-12")]
noncomputable abbrev AddressAddressUintHead.member := AddressAddressUintAttribs.member
@[deprecated AddressAddressUintAttribs.width (since := "2026-12-12")]
abbrev AddressAddressUintHead.width := AddressAddressUintAttribs.width
@[deprecated AddressAddressUintAttribs.Head.law (since := "2026-12-12")]
theorem AddressAddressUintHead.law : type_of% @AddressAddressUintAttribs.Head.law := @AddressAddressUintAttribs.Head.law

end Solcore.Prove.StdLaws
