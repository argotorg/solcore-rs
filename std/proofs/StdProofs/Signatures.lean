import StdProofs.Strings
import StdProofs.Opcodes
import Solcore.Prove.Project.Entry.Prepare

/-! Method signatures and selectors, by `solcore_derive` and the commands below. std's
`Selector<Method…>.compute` spells the arguments with `MethodFields` and keeps the hash's first
four bytes with `firstBytes4`, so a selector's arguments are a `MethodFields` package
(`solcore_fields_leaf`, `solcore_fields_pair`, `solcore_fields_tuple`); `solcore_sig_leaf` and
`solcore_sig_pair` give a type's signature string. The law of `opcodes.shr` it uses is
`Opcodes/Pure`'s `shr_law`. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary nominalWord)
open Project.Entry (field)

/-- The word kept by the bytes4 constructor for a method with these signature bytes. -/
def methodSelector (name args : Evm.Bytes) : Word :=
  (Evm.hashBytes (name ++ [40] ++ args ++ [41])).shiftRight (Word.ofNatModulo 224)

solcore_derive Sol.Std.std.firstBytes4.definition as FirstBytes4
  | (w : Word) => [.word w] yields (.ok (nominalWord Sol.Std.std.bytes4.id (w.shiftRight (Word.ofNatModulo 224))))
    leaving id

/-- Register the implementation and its public function with the same result and dictionary. -/
private def sigInstance (impl name base : Ident) (types members bytes : Term) : CommandElabM Unit := do
  let bs := field name `bytes
  let member := field name `member
  elabCommand (← `(def $bs : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $(field impl `signature) $types $members))
  elabCommand (← `(solcore_derive $(field impl `sigStr.definition) as $name in $base
      at $types with evidenceDictionary $members
    | (proxy : Value) => [proxy] yields (.ok (.string $bs)) leaving id))
  elabCommand (← `(solcore_derive Sol.Std.dispatch.sigStr.definition as $(field name `Call) in $base
      at [($member).goal.subject] with evidenceDictionary [$member]
    | (proxy : Value) => [proxy] yields (.ok (.string $bs)) leaving id))

syntax "solcore_sig_leaf " ident " as " ident (" in " ident)? " := " str : command
syntax "solcore_sig_pair " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_sig_leaf $impl as $name $[in $base]? := $s:str) => do
    sigInstance impl name (base.getD (mkIdent ``Sol.Std.program)) (← `([])) (← `([]))
      (← `(($s).toUTF8.data.toList))
  | `(solcore_sig_pair $left $right as $name $[in $base]?) => do
    let a := field left `member
    let b := field right `member
    sigInstance (mkIdent `Sol.Std.dispatch.«impl#SigString<($0,$1)>») name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(field left `bytes) ++ [44] ++ $(field right `bytes)))

/-- Register a `MethodFields` implementation's `methodFields` with its spelling. -/
private def fieldsInstance (impl name base : Ident) (types members bytes : Term) : CommandElabM Unit := do
  let bs := field name `bytes
  let member := field name `member
  elabCommand (← `(def $bs : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $(field impl `signature) $types $members))
  elabCommand (← `(solcore_derive $(field impl `methodFields.definition) as $name in $base
      at $types with evidenceDictionary $members
    | (proxy : Value) => [proxy] yields (.ok (.string $bs)) leaving id))

/-- `MethodFields` of one type through its `SigString` package (the default implementation). -/
syntax "solcore_fields_leaf " ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a pair: the two spellings joined by a comma. -/
syntax "solcore_fields_pair " ident ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a `TupleValue`: the inner spelling in parentheses. -/
syntax "solcore_fields_tuple " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_leaf $sig as $name $[in $base]?) => do
    let s := field sig `member
    fieldsInstance (mkIdent `Sol.Std.dispatch.«impl#MethodFields<$0>») name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($s).goal.subject])) (← `([$s])) (field sig `bytes)
  | `(solcore_fields_pair $left $right as $name $[in $base]?) => do
    let a := field left `member
    let b := field right `member
    fieldsInstance (mkIdent `Sol.Std.dispatch.«impl#MethodFields<($0,$1)>») name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(field left `bytes) ++ [44] ++ $(field right `bytes)))
  | `(solcore_fields_tuple $inner as $name $[in $base]?) => do
    let a := field inner `member
    fieldsInstance (mkIdent `Sol.Std.dispatch.«impl#MethodFields<TupleValue($0)>») name
      (base.getD (mkIdent ``Sol.Std.program)) (← `([($a).goal.subject])) (← `([$a]))
      (← `([40] ++ $(field inner `bytes) ++ [41]))

/-- Supply the name's `SigString` package and the arguments' `MethodFields` package, followed by
payability, result and callback types. -/
syntax "solcore_selector " ident ident " as " ident (" in " ident)? " at " "[" term ", " term ", " term "]" : command

elab_rules : command
  | `(solcore_selector $name $args as $label $[in $base]? at [$pay, $ret, $fn]) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let n := field name `member
    let a := field args `member
    let method := mkIdent `Sol.Std.dispatch.«impl#Selector<Method($0,$1,$2,$3,$4)>».compute.definition
    elabCommand (← `(solcore_prepare $method as $label in $base
      at [($n).goal.subject, $pay, ($a).goal.subject, $ret, $fn] with evidenceDictionary [$n, $a]))
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (proxy : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [proxy]) h
          (.ok (nominalWord Sol.Std.std.bytes4.id (methodSelector $(field name `bytes) $(field args `bytes)))) h.evm := by
      solcore_run $label:ident [methodSelector, nominalWord]))

solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bool>» as SigBool := "bool"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<address>» as SigAddress := "address"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<()>» as SigUnit := ""
solcore_sig_pair SigAddress SigBool as SigAddressBool

solcore_fields_leaf SigBool as FieldsBool
solcore_fields_leaf SigAddress as FieldsAddress
solcore_fields_leaf SigUnit as FieldsUnit
solcore_fields_pair FieldsAddress FieldsBool as FieldsAddressBool
solcore_fields_tuple FieldsAddressBool as FieldsTupleAddressBool

solcore_selector SigBool FieldsAddressBool as BoolSelector at
  [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .unit, .function (.product addressTy .bool) .unit]

theorem boolSelector_hash :
    Evm.hashBytes (SigBool.bytes ++ [40] ++ FieldsAddressBool.bytes ++ [41]) =
      Word.ofNatModulo 0x56cbc2ce17d83f5c0a0249aaf27711dee5795785126138b1443722e8020e457f := by decide +kernel

theorem boolSelector_word : methodSelector SigBool.bytes FieldsAddressBool.bytes = Word.ofNatModulo 0x56cbc2ce := by
  rw [methodSelector, boolSelector_hash]
  rfl

theorem boolSelector_returns {p} (ext : Sol.Std.program.Extends p) (proxy : Value) (s : Evm.State) :
    Returns p (BoolSelector.body p) BoolSelector.evidence [proxy] s
      (nominalWord Sol.Std.std.bytes4.id (Word.ofNatModulo 0x56cbc2ce)) s := by
  solcore_project BoolSelector [boolSelector_word]

/-- A tuple argument is spelled in parentheses. -/
example : FieldsTupleAddressBool.bytes = "(address,bool)".toUTF8.data.toList := by decide +kernel

end Solcore.Prove.StdLaws
