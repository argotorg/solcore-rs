import Solcore.Prove.Std.Laws.Strings

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

/-- The word kept by the bytes4 constructor for a method with these signature bytes. -/
def methodSelector (name args : Evm.Bytes) : Word :=
  (Evm.hashBytes (name ++ [40] ++ args ++ [41])).shiftRight (Word.ofNatModulo 224)

solcore_prepare Sol.Std.opcodes.shr.definition as Shr

@[solcore_law] theorem shr_law {p} (ext : Sol.Std.program.Extends p) (n x : Word) (h : Heap) :
    CallOutcome (applyFunction p Shr.instantiation [] [.word n, .word x]) h
      (.ok (.word (x.shiftRight n))) h.evm := by solcore_opcode Shr at 0 [Evm.shr]

private def field (label : Ident) (suffix : Name) := mkIdentFrom label (label.getId ++ suffix)

/-- Register the implementation and its public function with the same result and dictionary. -/
private def sigInstance (impl name base : Ident) (types members bytes : Term) : CommandElabM Unit := do
  let bs := field name `bytes
  let member := field name `member
  elabCommand (← `(def $bs : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := discharge $(field impl `signature) $types $members))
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

/-- Supply the name and arguments' signature packages, followed by payability, result and callback types. -/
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
          (.ok (wrapped Sol.Std.std.bytes4.id (methodSelector $(field name `bytes) $(field args `bytes)))) h.evm := by
      solcore_run $label:ident [methodSelector, wrapped]))

solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bool>» as SigBool := "bool"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<address>» as SigAddress := "address"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<()>» as SigUnit := ""
solcore_sig_pair SigAddress SigBool as SigAddressBool

solcore_selector SigBool SigAddressBool as BoolSelector at
  [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .unit, .function (.product addressTy .bool) .unit]

theorem boolSelector_hash :
    Evm.hashBytes (SigBool.bytes ++ [40] ++ SigAddressBool.bytes ++ [41]) =
      Word.ofNatModulo 0x56cbc2ce17d83f5c0a0249aaf27711dee5795785126138b1443722e8020e457f := by decide +kernel

theorem boolSelector_word : methodSelector SigBool.bytes SigAddressBool.bytes = Word.ofNatModulo 0x56cbc2ce := by
  rw [methodSelector, boolSelector_hash]
  rfl

theorem boolSelector_returns {p} (ext : Sol.Std.program.Extends p) (proxy : Value) (s : Evm.State) :
    Returns p (BoolSelector.body p) BoolSelector.evidence [proxy] s
      (wrapped Sol.Std.std.bytes4.id (Word.ofNatModulo 0x56cbc2ce)) s := by
  solcore_result BoolSelector [boolSelector_word]

end Solcore.Prove.StdLaws
