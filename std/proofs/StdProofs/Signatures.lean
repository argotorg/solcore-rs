import StdProofs.Strings
import StdProofs.Opcodes
import Solcore.Prove.Project.Entry.Prepare

/-! Method signatures and selectors, by `solcore_derive` and the commands below. std's
`Selector<Method…>.compute` spells the arguments with `MethodFields` and keeps the hash's first
four bytes with `firstBytes4`, so a selector's arguments are a `MethodFields` package
(`solcore_fields_leaf`, `solcore_fields_pair`, `solcore_fields_tuple`); `solcore_sig_leaf` and
`solcore_sig_pair` give a type's signature string. A pair's head is one ABI value, spelled by
`ABITypeString` (`MethodElement` in a method's arguments): a pair there is a nested tuple. The law of `opcodes.shr` it uses is
`Opcodes/Pure`'s `shr_law`. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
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

/-- Register a spelling body of `impl` (its method `method`) at these types and members: the body
returns the string `bytes` for any proxy. With `call`, also std's `sigStr` at the package's type. -/
private def spellingInstance (impl : Ident) (method : Name) (name base : Ident) (types members bytes : Term)
    (call : Bool := false) : CommandElabM Unit := do
  let bs := field name `bytes
  let member := field name `member
  elabCommand (← `(def $bs : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $(field impl `signature) $types $members))
  elabCommand (← `(solcore_derive $(mkIdent (impl.getId ++ method ++ `definition)) as $name in $base
      at $types with evidenceDictionary $members
    | (proxy : Value) => [proxy] yields (.ok (.string $bs)) leaving id))
  if call then
    elabCommand (← `(solcore_derive Sol.Std.dispatch.sigStr.definition as $(field name `Call) in $base
        at [($member).goal.subject] with evidenceDictionary [$member]
      | (proxy : Value) => [proxy] yields (.ok (.string $bs)) leaving id))

private def signatureImpl (s : String) : Ident := mkIdent (`Sol.Std.dispatch ++ Name.mkSimple s!"impl#{s}")

/-- The implementation whose evidence a package's `member` is, as its name's last part:
`impl#SigString<bool>` for `SigBool`. -/
private def packageImpl (pkg : Ident) : CommandElabM String := liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo (field pkg `member)
  let some v := (← getEnv).find? n |>.bind (·.value?) | throwErrorAt pkg "{n} has no value"
  let some sig := (v.getAppArgs[0]?).bind (·.constName?) | throwErrorAt pkg "{n} is not an implementation's evidence"
  return sig.getPrefix.getString!

/-- What a package's type is when it is the unit or a pair, the two types whose element view is
not the default one. -/
private def headShape (pkg : Ident) : CommandElabM (Option String) := liftTermElabM do
  let e ← Term.elabTerm (← `(($(field pkg `member)).goal.subject)) (some (mkConst ``TypeSystem.Ty))
  let e ← whnf (← instantiateMVars e)
  if e.isAppOf ``TypeSystem.Ty.product then return some "a pair"
  if e.isAppOfArity ``TypeSystem.Ty.constructor 1 then
    let c ← whnf e.appArg!
    if c.isAppOfArity ``TypeSystem.TypeConstructorId.builtin 1 then
      if (← whnf c.appArg!).isConstOf ``TypeSystem.BuiltinType.unit then return some "the unit"
  return none

/-- A pair's head: one ABI value. `pkg` is the head's package of `trait` (`ABITypeString`,
`MethodElement`), or, where its type is neither the unit nor a pair, its package of `plain`
(`SigString`, `MethodFields`), over which this registers std's default `trait` impl as `name`:
the default element step, whose spelling is the plain one. -/
private def headPackage (pkg name base : Ident) (trait plain method : String) : CommandElabM Ident := do
  let impl ← packageImpl pkg
  if impl.startsWith s!"impl#{trait}<" then return pkg
  unless impl.startsWith s!"impl#{plain}<" do
    throwErrorAt pkg "{pkg} is neither a {trait} nor a {plain} package (it is {impl}'s)"
  if let some shape ← headShape pkg then
    throwErrorAt pkg "{pkg}'s type is {shape}, whose {trait} is not the default: give its {trait} package"
  let a := field pkg `member
  spellingInstance (signatureImpl s!"{trait}<$0>") (Name.mkSimple method) name base
    (← `([($a).goal.subject])) (← `([$a])) (field pkg `bytes)
  return name

syntax "solcore_sig_leaf " ident " as " ident (" in " ident)? " := " str : command
/-- `SigString` of a pair: the head's `ABITypeString` spelling and the tail's `SigString` spelling
joined by a comma. The head is an `ABITypeString` package, or a `SigString` package at a type
that is neither the unit nor a pair, taken through the default `ABITypeString` (`N.Head`). -/
syntax "solcore_sig_pair " ident ident " as " ident (" in " ident)? : command
/-- `ABITypeString` of a type through its `SigString` package (the default implementation). -/
syntax "solcore_type_leaf " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_sig_leaf $impl as $name $[in $base]? := $s:str) => do
    spellingInstance impl `sigStr name (base.getD (mkIdent ``Sol.Std.program)) (← `([])) (← `([]))
      (← `(($s).toUTF8.data.toList)) true
  | `(solcore_sig_pair $left $right as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let head ← headPackage left (field name `Head) base "ABITypeString" "SigString" "typeStr"
    let a := field head `member
    let b := field right `member
    spellingInstance (signatureImpl "SigString<($0,$1)>") `sigStr name base
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(field head `bytes) ++ [44] ++ $(field right `bytes))) true
  | `(solcore_type_leaf $sig as $name $[in $base]?) => do
    let a := field sig `member
    spellingInstance (signatureImpl "ABITypeString<$0>") `typeStr name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($a).goal.subject])) (← `([$a])) (field sig `bytes)

/-- `MethodFields` of one type through its `SigString` package (the default implementation). -/
syntax "solcore_fields_leaf " ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a pair: the head's `MethodElement` spelling and the tail's `MethodFields`
spelling joined by a comma. The head is a `MethodElement` package, or a `MethodFields` package at a
type that is neither the unit nor a pair, taken through the default `MethodElement` (`N.Head`). -/
syntax "solcore_fields_pair " ident ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a `TupleValue`: the inner spelling in parentheses. -/
syntax "solcore_fields_tuple " ident " as " ident (" in " ident)? : command
/-- `MethodElement` of a type through its `MethodFields` package (the default implementation). -/
syntax "solcore_element_leaf " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_leaf $sig as $name $[in $base]?) => do
    let s := field sig `member
    spellingInstance (signatureImpl "MethodFields<$0>") `methodFields name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($s).goal.subject])) (← `([$s])) (field sig `bytes)
  | `(solcore_fields_pair $left $right as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let head ← headPackage left (field name `Head) base "MethodElement" "MethodFields" "methodElement"
    let a := field head `member
    let b := field right `member
    spellingInstance (signatureImpl "MethodFields<($0,$1)>") `methodFields name base
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(field head `bytes) ++ [44] ++ $(field right `bytes)))
  | `(solcore_fields_tuple $inner as $name $[in $base]?) => do
    let a := field inner `member
    spellingInstance (signatureImpl "MethodFields<TupleValue($0)>") `methodFields name
      (base.getD (mkIdent ``Sol.Std.program)) (← `([($a).goal.subject])) (← `([$a]))
      (← `([40] ++ $(field inner `bytes) ++ [41]))
  | `(solcore_element_leaf $fields as $name $[in $base]?) => do
    let a := field fields `member
    spellingInstance (signatureImpl "MethodElement<$0>") `methodElement name (base.getD (mkIdent ``Sol.Std.program))
      (← `([($a).goal.subject])) (← `([$a])) (field fields `bytes)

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
      Word.ofNatModulo 0x56cbc2ce17d83f5c0a0249aaf27711dee5795785126138b1443722e8020e457f := by
  rw [Tactic.Keccak.hashBytes_eq]
  decide +kernel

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
