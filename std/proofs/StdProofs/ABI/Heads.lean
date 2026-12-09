import StdProofs.Derive
import StdProofs.Dispatch

/-! Static ABI head widths and the designated dictionaries to compose them at a pair. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)

solcore_data UnitHead.member : TraitEvidence := discharge Sol.Std.std.«impl#ABIAttribs<()>».signature [] []
abbrev UnitHead.width : Word := Word.zero

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

private def headInstance (impl label : Ident) (types children width : Term) : CommandElabM Unit := do
  let member := part label `member
  let size := part label `width
  elabCommand (← `(solcore_data $member : TraitEvidence := discharge $(part impl `signature) $types $children))
  elabCommand (← `(abbrev $size : Word := $width))
  elabCommand (← `(solcore_derive $(part impl `headSize.definition) as $label at $types with evidenceDictionary $children
    | (proxy : Value) => [proxy] yields (.ok (.word $size)) leaving id))

elab "solcore_abi_word_head " impl:ident " as " label:ident : command => do
  headInstance impl label (← `([])) (← `([])) (← `(Word.ofNatModulo 32))

/-- Compose head sizes at the same evidence std uses for this pair. -/
elab "solcore_abi_head_pair " a:ident b:ident " as " label:ident : command => do
  let x := part a `member
  let y := part b `member
  headInstance (mkIdent `Sol.Std.std.«impl#ABIAttribs<($0,$1)>») label
    (← `([($x).goal.subject, ($y).goal.subject])) (← `([$x, $y]))
    (← `(($(part a `width)).add $(part b `width)))

solcore_abi_word_head Sol.Std.std.«impl#ABIAttribs<uint256>» as UintHead
solcore_abi_word_head Sol.Std.std.«impl#ABIAttribs<address>» as AddressHead
solcore_abi_word_head Sol.Std.std.«impl#ABIAttribs<bool>» as BoolHead
solcore_abi_head_pair AddressHead UintHead as AddressUintHead
solcore_abi_head_pair AddressHead AddressUintHead as AddressAddressUintHead

end Solcore.Prove.StdLaws

