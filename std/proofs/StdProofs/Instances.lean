import StdProofs.Generic
import StdProofs.Comparison

/-! Specialize the loaded impl and prove its law with the dictionaries used by the caller.
`maxWord`'s law is in `Comparison`. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

private def child (label : Ident) (field : Name) : Ident := mkIdentFrom label (label.getId ++ field)

/-- Put the source type in the same constructor form that the evaluator passes to a callee. -/
def typeSyntax (ty : Term) : CommandElabM Term := liftTermElabM do
  let t ← Term.elabTermAndSynthesize ty (some (mkConst ``TypeSystem.Ty))
  let normalized ← Tactic.loadedTerm (← instantiateMVars t)
  withOptions (fun opts => (opts.setBool `pp.fullNames true).setBool `pp.notation false) do
    PrettyPrinter.delab normalized

syntax "solcore_storage_rep " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_rep at $ty as $name:ident $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition
      as $name in $base at [$ty]))
    let body := child name `body
    let law := child name `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (w : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [storageRef Sol.Std.std.storage.id $ty w]) h
          (.ok (.word w)) h.evm := storageRep_law (by solcore_extension) _ ($(child name `extendsInputs) p ext) w h))

/-- A size dictionary paired with its source type and the actual result of its size method. -/
structure Layout where
  type : TypeSystem.Ty
  member : TraitEvidence
  slots : Nat

private def leaf (impl : ProgramImplementationSignature) (slots : Nat) : Layout :=
  ⟨impl.head.subject, discharge impl [] [], slots⟩

solcore_data SizeUnit.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<()>».signature 0
solcore_data SizeWord.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<word>».signature 1
solcore_data SizeAddress.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<address>».signature 1
solcore_data SizeUint.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<uint256>».signature 1
solcore_data SizeBool.layout : Layout :=
  let bool := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
  ⟨bool, discharge Sol.Std.std.«impl#StorageSize<$0>».signature [bool] [], 1⟩

/-- Register a concrete size law and the evidence a parent impl receives when it calls it. -/
def sizeInstance (name sig base : Ident) (types children slots : Term) (mapping : Bool) :
    CommandElabM Unit := do
  let method := child sig `size.definition
  let signature := child sig `signature
  let layout := child name `layout
  let body := child name `body
  let dict := child name `evidence
  let law := child name `law
  elabCommand (← `(solcore_prepare $method as $name in $base at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $layout : Layout :=
    let ev := discharge $signature $types $children
    ⟨ev.goal.subject, ev, $slots⟩))
  -- Quote the magnitude so the simp index is independent of the names of child layouts.
  let n ← liftTermElabM do
    let e ← Term.elabTermAndSynthesize slots (some (mkConst ``Nat))
    let some n ← getNatValue? (← whnf e) | throwErrorAt slots "expected a closed layout size"
    pure (Syntax.mkNumLit (toString n))
  let proof ← if mapping then `(tactic| (apply mapSize_law (by solcore_extension); exact $(child name `extendsInputs) _ ‹_›))
               else `(tactic| solcore_run $name:ident)
  elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
      (proxy : Value) (h : Heap) : CallOutcome (invokeBody p ($body p) $dict [proxy]) h
        (.ok (.word (Word.ofNatModulo $n))) h.evm := by $proof:tactic))

syntax "solcore_size_pair " ident ident " as " ident (" in " ident)? : command
syntax "solcore_size_sum " ident ident " as " ident (" in " ident)? : command
syntax "solcore_size_mapping " term:max term:max " as " ident (" in " ident)? : command

def binarySize (a b label base : Ident) (sum : Bool) : CommandElabM Unit := do
  let x := child a `layout
  let y := child b `layout
  let sig := mkIdent <| if sum then `Sol.Std.StorageGeneric.«impl#StorageSize<sum($0,$1)>»
    else `Sol.Std.std.«impl#StorageSize<($0,$1)>»
  let slots ← if sum then `(1 + max ($x).slots ($y).slots) else `(($x).slots + ($y).slots)
  sizeInstance label sig base (← `([($x).type, ($y).type])) (← `([($x).member, ($y).member])) slots false

elab_rules : command
  | `(solcore_size_pair $a $b as $name $[in $base]?) => binarySize a b name (base.getD (mkIdent ``Sol.Std.program)) false
  | `(solcore_size_sum $a $b as $name $[in $base]?) => binarySize a b name (base.getD (mkIdent ``Sol.Std.program)) true
  | `(solcore_size_mapping $k $v as $name $[in $base]?) => do
    sizeInstance name (mkIdent `Sol.Std.std.«impl#StorageSize<mapping($0,$1)>») (base.getD (mkIdent ``Sol.Std.program))
      (← `([$k, $v])) (← `([])) (← `(1)) true

/-- Prepare the storage representation, the reference's load, mapping lookup and lvalue index laws
together. The key representation names its impl evidence and its one-word value constructor.
`CanStore<storage<mapping(k => v)>, storage<mapping(k => v)>>.load` returns the reference itself:
a mapping field passed to a `storage<mapping(…)>` parameter is loaded so. -/
syntax "solcore_mapping " term:max term:max " using " term:max term:max " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_mapping $k $v using $rep $encode as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let k ← typeSyntax k
    let v ← typeSyntax v
    let map ← typeSyntax (← `(mapType $k $v))
    let storage := child name `StorageRep
    let lookup := child name `Lookup
    let index := child name `Index
    elabCommand (← `(solcore_storage_rep at $map as $storage in $base))
    let load := child name `Load
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#CanStore<storage(mapping($0,$1)),storage(mapping($0,$1))>».load.definition
      as $load in $base at [$k, $v]))
    let body := child load `body
    let law := child load `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [storageRef Sol.Std.std.storage.id $map m]) h
          (.ok (storageRef Sol.Std.std.storage.id $map m)) h.evm := by
          solcore_run $load:ident))
    let impl := mkIdent `Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>»
    let method := child impl `lookup.definition
    let sig := child impl `signature
    elabCommand (← `(solcore_prepare $method as $lookup in $base at [$k, $v] with evidenceDictionary [$rep]))
    let body := child lookup `body
    let ev := child lookup `evidence
    let law := child lookup `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m key : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) $ev
          [.product (storageRef Sol.Std.std.storage.id $map m) ($encode key)]) h (.ok (storageRef Sol.Std.std.storage.id $v (mapSlot m key)))
            (hashMemory m key h.evm) := by
          solcore_run $lookup:ident))
    elabCommand (← `(solcore_prepare Sol.Std.std.lidx.definition as $index in $base
      at [TypeSystem.Ty.nominal Sol.Std.std.storage.id [$map], $k, TypeSystem.Ty.nominal Sol.Std.std.storage.id [$v]]
      with evidenceDictionary [discharge $sig [$k, $v] [$rep]]))
    let inst := child index `instantiation
    let ev := child index `evidence
    let law := child index `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m key : Word) (h : Heap) : CallOutcome (applyFunction p $inst $ev [storageRef Sol.Std.std.storage.id $map m, $encode key]) h
          (.ok (storageRef Sol.Std.std.storage.id $v (mapSlot m key))) (hashMemory m key h.evm) := by
          solcore_run $index:ident))

end Solcore.Prove.StdLaws
