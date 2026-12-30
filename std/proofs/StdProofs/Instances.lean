import StdProofs.Generic
import StdProofs.Comparison
import Solcore.Prove.Project.Entry.Prepare

/-! Storage commands over std's impls at the types a caller names, and the size layouts they share.

- `solcore_storage_rep at T as N` prepares `Typedef<storage<T>, word>.rep` at `T` and proves
  `N.law`: the reference's word.
- `Layout` pairs a `StorageSize` dictionary with its type and its slot count. std's leaves have
  theirs here (`SizeUnit`, `SizeWord`, `SizeAddress`, `SizeUint`, `SizeBool`, listed in
  `stdLayouts`); `solcore_size_pair`, `solcore_size_sum` and `solcore_size_mapping` prepare the size
  method at a pair, a `sum` or a mapping of known layouts and prove `N.law`, its slot count
  (`sizeInstance`). `Layout.lean` finds or prepares a layout for any type built from these.
- `solcore_mapping K V using rep encode as N` proves a mapping's storage laws at `K => V`: the
  reference's word (`N.StorageRep`), its load (`N.Load`), the lookup of a key (`N.Lookup`) and the
  lvalue index (`N.Index`). With `reading S decode`, where `S` is `storage<V>: CanStore<V>`'s
  evidence and `decode` gives the value a slot's word loads (`fun w => e` or a function), it also
  proves `m[key]`'s read (`N.Rvalue`, `RValueIdxAccess`).

`loadedType`, `loadedSyntax` and `typeSyntax` put a source type in the constructor form the
evaluator passes to a callee, as an expression or as syntax for a generated command. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Project.Entry (field)

/-- Elaborate a source type and put it in the constructor form the evaluator passes to a callee. -/
def loadedType (ty : Term) : TermElabM Expr := do
  let t ← Term.elabTermAndSynthesize ty (some (mkConst ``TypeSystem.Ty))
  Tactic.loadedTerm (← instantiateMVars t)

/-- Loaded data as syntax, with full names and no notation, for a generated command. -/
def loadedSyntax (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- A source type as syntax in the constructor form (`loadedType`, then `loadedSyntax`). -/
def typeSyntax (ty : Term) : CommandElabM Term := do
  loadedSyntax (← liftTermElabM (loadedType ty))

syntax "solcore_storage_rep " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_rep at $ty as $name:ident $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition
      as $name in $base at [$ty]))
    let body := field name `body
    let law := field name `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (w : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [storageRef Sol.Std.std.storage.id $ty w]) h
          (.ok (.word w)) h.evm := storageRep_law (by solcore_extension) _ ($(field name `extendsInputs) p ext) w h))

/-- A size dictionary paired with its source type and the actual result of its size method. -/
structure Layout where
  type : TypeSystem.Ty
  member : TraitEvidence
  slots : Nat

private def leaf (impl : ProgramImplementationSignature) (slots : Nat) : Layout :=
  ⟨impl.head.subject, implEvidence impl [] [], slots⟩

solcore_data SizeUnit.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<()>».signature 0
solcore_data SizeWord.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<word>».signature 1
solcore_data SizeAddress.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<address>».signature 1
solcore_data SizeUint.layout : Layout := leaf Sol.Std.std.«impl#StorageSize<uint256>».signature 1
solcore_data SizeBool.layout : Layout :=
  let bool := TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
  ⟨bool, implEvidence Sol.Std.std.«impl#StorageSize<$0>».signature [bool] [], 1⟩

/-- std's leaf layouts above: `Layout.lean`'s `layoutFor` takes one of these for a type it
matches before it prepares a size. -/
def stdLayouts : Array Name :=
  #[``SizeUnit.layout, ``SizeWord.layout, ``SizeUint.layout, ``SizeAddress.layout, ``SizeBool.layout]

/-- Register a concrete size law and the evidence a parent impl receives when it calls it. -/
def sizeInstance (name sig base : Ident) (types children slots : Term) (mapping : Bool) :
    CommandElabM Unit := do
  let method := field sig `size.definition
  let signature := field sig `signature
  let layout := field name `layout
  let body := field name `body
  let dict := field name `evidence
  let law := field name `law
  elabCommand (← `(solcore_prepare $method as $name in $base at $types with evidenceDictionary $children))
  elabCommand (← `(solcore_data $layout : Layout :=
    let ev := implEvidence $signature $types $children
    ⟨ev.goal.subject, ev, $slots⟩))
  -- Quote the magnitude so the simp index is independent of the names of child layouts.
  let n ← liftTermElabM do
    let e ← Term.elabTermAndSynthesize slots (some (mkConst ``Nat))
    let some n ← getNatValue? (← whnf e) | throwErrorAt slots "expected a closed layout size"
    pure (Syntax.mkNumLit (toString n))
  let proof ← if mapping then `(tactic| (apply mapSize_law (by solcore_extension); exact $(field name `extendsInputs) _ ‹_›))
               else `(tactic| solcore_run $name:ident)
  elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
      (proxy : Value) (h : Heap) : CallOutcome (invokeBody p ($body p) $dict [proxy]) h
        (.ok (.word (Word.ofNatModulo $n))) h.evm := by $proof:tactic))

syntax "solcore_size_pair " ident ident " as " ident (" in " ident)? : command
syntax "solcore_size_sum " ident ident " as " ident (" in " ident)? : command
syntax "solcore_size_mapping " term:max term:max " as " ident (" in " ident)? : command

/-- The size at a pair (`a`'s slots, then `b`'s) or at a `sum` (a tag word and the larger
payload) of the layouts `a` and `b`. -/
def binarySize (a b label base : Ident) (sum : Bool) : CommandElabM Unit := do
  let x := field a `layout
  let y := field b `layout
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

solcore_law_command "solcore_size_pair" for Sol.Std "std.impl#StorageSize<($0,$1)>.size"
solcore_law_command "solcore_size_sum" for Sol.Std "StorageGeneric.impl#StorageSize<sum($0,$1)>.size"

/-- Prepare the storage representation, the reference's load, mapping lookup and lvalue index laws
together. The key representation names its impl evidence and its one-word value constructor.
`CanStore<storage<mapping(k => v)>, storage<mapping(k => v)>>.load` returns the reference itself:
a mapping field passed to a `storage<mapping(…)>` parameter is loaded so. -/
syntax "solcore_mapping " term:max term:max " using " term:max term:max " as " ident (" in " ident)?
  (&" reading " term:max term:max)? : command

elab_rules : command
  | `(solcore_mapping $k $v using $rep $encode as $name $[in $base]? $[reading $store $decode]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let k ← typeSyntax k
    let v ← typeSyntax v
    let map ← typeSyntax (← `(mapType $k $v))
    let storage := field name `StorageRep
    let lookup := field name `Lookup
    let index := field name `Index
    elabCommand (← `(solcore_storage_rep at $map as $storage in $base))
    let load := field name `Load
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#CanStore<storage(mapping($0,$1)),storage(mapping($0,$1))>».load.definition
      as $load in $base at [$k, $v]))
    let body := field load `body
    let law := field load `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [storageRef Sol.Std.std.storage.id $map m]) h
          (.ok (storageRef Sol.Std.std.storage.id $map m)) h.evm := by
          solcore_run $load:ident))
    let impl := mkIdent `Sol.Std.std.«impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>»
    let method := field impl `lookup.definition
    let sig := field impl `signature
    elabCommand (← `(solcore_prepare $method as $lookup in $base at [$k, $v] with evidenceDictionary [$rep]))
    let body := field lookup `body
    let ev := field lookup `evidence
    let law := field lookup `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m key : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) $ev
          [.product (storageRef Sol.Std.std.storage.id $map m) ($encode key)]) h (.ok (storageRef Sol.Std.std.storage.id $v (mapSlot m key)))
            (hashMemory m key h.evm) := by
          solcore_run $lookup:ident))
    elabCommand (← `(solcore_prepare Sol.Std.std.lidx.definition as $index in $base
      at [TypeSystem.Ty.nominal Sol.Std.std.storage.id [$map], $k, TypeSystem.Ty.nominal Sol.Std.std.storage.id [$v]]
      with evidenceDictionary [implEvidence $sig [$k, $v] [$rep]]))
    let inst := field index `instantiation
    let ev := field index `evidence
    let law := field index `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m key : Word) (h : Heap) : CallOutcome (applyFunction p $inst $ev [storageRef Sol.Std.std.storage.id $map m, $encode key]) h
          (.ok (storageRef Sol.Std.std.storage.id $v (mapSlot m key))) (hashMemory m key h.evm) := by
          solcore_run $index:ident))
    let (some store, some decode) := (store, decode) | return
    let rvalue := field name `Rvalue
    elabCommand (← `(solcore_prepare
      Sol.Std.std.«impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>».lookup.definition
      as $rvalue in $base at [$k, $v] with evidenceDictionary [$store, $rep]))
    let word ← `(h.evm.storage (mapSlot m key))
    -- A `fun w => e` decoder is written out at the slot's word, so the law has no beta redex.
    let value ← match decode with
      | `(fun $w:ident => $e) =>
        pure ⟨e.raw.rewriteBottomUp fun s => if s.isIdent && s.getId == w.getId then word.raw else s⟩
      | _ => `($decode $word)
    let body := field rvalue `body
    let ev := field rvalue `evidence
    let law := field rvalue `law
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (m key : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) $ev
          [.product (storageRef Sol.Std.std.storage.id $map m) ($encode key)]) h (.ok $value)
            (hashMemory m key h.evm) := by
          solcore_run $rvalue:ident))

solcore_law_command "solcore_mapping" for Sol.Std
  "std.impl#LValueIdxAccess<(storage(mapping($0,$1)),$0),storage($1)>.lookup",
  "std.impl#RValueIdxAccess<(storage(mapping($0,$1)),$0),$1>.lookup"

end Solcore.Prove.StdLaws
