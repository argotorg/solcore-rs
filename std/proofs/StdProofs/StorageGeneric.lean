import StdProofs.Storage
import StdProofs.Layout

/-! `std/StorageGeneric.sol`: `CanStore` and `CanWrite` at `()`, pairs and `sum`.
`()` has fixed laws. `solcore_storage_generic at T as N` prepares the impls at a type built
from `()`, `word`, `uint256`, `address`, pairs and `sum`, children first, and proves each
node's laws from its children's, so a caller runs them without opening a body.
`StorageSize` at `sum` is `solcore_size_sum`'s. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

-- `sum<f, g>` as a source type.
solcore_data sumType : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty := fun f g =>
  TypeSystem.Ty.application (TypeSystem.Ty.application
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Prelude.sum.id)) f) g

-- `inl(v)` and `inr(v)` at `sum<f, g>`.
solcore_data inlValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value := fun f g v =>
  .constructed ⟨⟨Sol.Prelude.sum.id, 0⟩, [(⟨Sol.Prelude.sum.id, 0⟩, f), (⟨Sol.Prelude.sum.id, 1⟩, g)],
    [f], .application (.application (.constructor (.declaration Sol.Prelude.sum.id)) f) g⟩ [v]
solcore_data inrValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value := fun f g v =>
  .constructed ⟨⟨Sol.Prelude.sum.id, 1⟩, [(⟨Sol.Prelude.sum.id, 0⟩, f), (⟨Sol.Prelude.sum.id, 1⟩, g)],
    [g], .application (.application (.constructor (.declaration Sol.Prelude.sum.id)) f) g⟩ [v]

/-- A parent impl builds `storage(base)` in constructor form. Not a simp lemma, since other
proofs unfold `storageRef`: the generated proofs pass it. -/
theorem storage_constructed (t : TypeSystem.Ty) (w : Word) :
    Value.constructed ⟨⟨Sol.Std.std.storage.id, 0⟩, [(⟨Sol.Std.std.storage.id, 0⟩, t)],
      [.constructor (.builtin .word)], .application (.constructor (.declaration Sol.Std.std.storage.id)) t⟩
      [.word w] = storedAt t w := rfl

solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(()),()>».load.definition as UnitLoad
solcore_prepare Sol.Std.StorageGeneric.«impl#CanWrite<storage(()),()>».write.definition as UnitWrite
solcore_prepare Sol.Std.StorageGeneric.«impl#CanStore<storage(()),()>».store.definition as UnitStore
  with evidenceDictionary [discharge Sol.Std.StorageGeneric.«impl#CanWrite<storage(()),()>».signature [] []]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `CanStore<storage<()>, ()>.load` returns `()` and reads nothing. -/
@[solcore_law] theorem unitLoad_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitLoad.body p) [] [storedAt (.constructor (.builtin .unit)) k]) h
      (.ok .unit) h.evm := by
  solcore_run UnitLoad

/-- `CanWrite<storage<()>, ()>.write` and `CanStore<storage<()>, ()>.store` leave the state. -/
@[solcore_law] theorem unitWrite_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitWrite.body p) [] [storedAt (.constructor (.builtin .unit)) k, .unit]) h
      (.ok .unit) h.evm := by
  solcore_run UnitWrite

@[solcore_law] theorem unitStore_law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitStore.body p) UnitStore.evidence
      [storedAt (.constructor (.builtin .unit)) k, .unit]) h (.ok .unit) h.evm := by
  solcore_run UnitStore

end

private def child (label : Ident) (field : Name) : Ident := mkIdentFrom label (label.getId ++ field)

private inductive Leaf where
  | unit | word | uint | address

/-- A type with a structural storage impl; each node keeps its loaded type and that type's syntax. -/
private inductive Shape where
  | leaf (type : Expr) (ty : Term) (kind : Leaf)
  | pair (type : Expr) (ty : Term) (a b : Shape)
  | sum (type : Expr) (ty : Term) (f g : Shape)

private def Shape.type : Shape → Expr
  | .leaf e .. | .pair e .. | .sum e .. => e

private def Shape.ty : Shape → Term
  | .leaf _ t _ | .pair _ t .. | .sum _ t .. => t

/-- The slots of `StorageSize`: a tag word and the larger payload for `sum`. -/
private def Shape.slots : Shape → Nat
  | .leaf _ _ .unit => 0
  | .leaf .. => 1
  | .pair _ _ a b => a.slots + b.slots
  | .sum _ _ f g => 1 + max f.slots g.slots

private def leafKind? (e : Expr) : Option Leaf := do
  let_expr TypeSystem.Ty.constructor id := e | none
  if let some b := id.app1? ``TypeSystem.TypeConstructorId.builtin then
    if b.isConstOf ``TypeSystem.BuiltinType.unit then return .unit
    if b.isConstOf ``TypeSystem.BuiltinType.word then return .word
  if let some d := id.app1? ``TypeSystem.TypeConstructorId.declaration then
    if d.isConstOf ``Sol.Std.std.uint256.id then return .uint
    if d.isConstOf ``Sol.Std.std.address.id then return .address
  none

private def sum? (e : Expr) : Option (Expr × Expr) := do
  let_expr TypeSystem.Ty.application fg g := e | none
  let_expr TypeSystem.Ty.application s f := fg | none
  let_expr TypeSystem.Ty.constructor id := s | none
  let_expr TypeSystem.TypeConstructorId.declaration d := id | none
  guard (d.isConstOf ``Sol.Prelude.sum.id)
  some (f, g)

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

private partial def shapeOf (e : Expr) : CommandElabM Shape := do
  let t ← termOf e
  if let some kind := leafKind? e then return .leaf e t kind
  if let some (f, g) := sum? e then return .sum e t (← shapeOf f) (← shapeOf g)
  let_expr TypeSystem.Ty.product a b := e | throwError "no structural storage impl for{indentExpr e}"
  return .pair e t (← shapeOf a) (← shapeOf b)

/-- The impl of `CanStore` (`store`) or `CanWrite` at a node. -/
private def implOf (store : Bool) : Shape → Name
  | .leaf _ _ .unit => if store then `Sol.Std.StorageGeneric.«impl#CanStore<storage(()),()>»
      else `Sol.Std.StorageGeneric.«impl#CanWrite<storage(()),()>»
  | .leaf _ _ .word => if store then `Sol.Std.std.«impl#CanStore<storage(word),word>»
      else `Sol.Std.std.«impl#CanWrite<storage(word),word>»
  | .leaf _ _ .uint => if store then `Sol.Std.std.«impl#CanStore<storage(uint256),uint256>»
      else `Sol.Std.std.«impl#CanWrite<storage(uint256),uint256>»
  | .leaf _ _ .address => if store then `Sol.Std.std.«impl#CanStore<storage(address),address>»
      else `Sol.Std.std.«impl#CanWrite<storage(address),address>»
  | .pair .. => if store then `Sol.Std.StorageGeneric.«impl#CanStore<storage(($0,$1)),($0,$1)>»
      else `Sol.Std.StorageGeneric.«impl#CanWrite<storage(($0,$1)),($0,$1)>»
  | .sum .. => if store then `Sol.Std.StorageGeneric.«impl#CanStore<storage(sum($0,$1)),sum($0,$1)>»
      else `Sol.Std.StorageGeneric.«impl#CanWrite<storage(sum($0,$1)),sum($0,$1)>»

mutual
/-- The impl evidence a node's impl takes, in its `where` order: for a pair the first
component's capability and size and the second's capability, for a sum both capabilities. -/
private partial def children (base label : Ident) (store : Bool) : Shape → CommandElabM (Array Term)
  | .leaf .. => return #[]
  | .pair _ _ a b => do
    let size ← layoutFor base (child label `LeftSize) a.type
    return #[← evidence base (child label `Left) store a, ← `(Layout.member $(child size `layout)),
      ← evidence base (child label `Right) store b]
  | .sum _ _ f g => return #[← evidence base (child label `Left) store f,
      ← evidence base (child label `Right) store g]

private partial def evidence (base label : Ident) (store : Bool) (s : Shape) : CommandElabM Term := do
  let sig := mkIdent (implOf store s ++ `signature)
  match s with
  | .leaf .. => `(discharge $sig [] [])
  | .pair _ _ a b | .sum _ _ a b => `(discharge $sig [$(a.ty), $(b.ty)] [$(← children base label store s),*])
end

private def offset (slot : Term) (n : Nat) : CommandElabM Term :=
  if n == 0 then `(Word.add $slot Word.zero)
  else `(Word.add $slot (Word.ofNatModulo $(Syntax.mkNumLit (toString n))))

/-- What a load returns: a tag test per sum, and at each outcome the value and the address
checks on its path. As in the body, a tag word other than 0 reads the `inr` payload. -/
private inductive Tree where
  | leaf (value : Term) (guards : Array Term)
  | branch (cond : Term) (yes no : Tree)

private partial def loadTree (h : Ident) (s : Shape) (slot : Term) (guards : Array Term)
    (next : Term → Array Term → CommandElabM Tree) : CommandElabM Tree := do
  match s with
  | .leaf _ _ .unit => next (← `(Value.unit)) guards
  | .leaf _ _ .word => next (← `(Value.word (($h).evm.storage $slot))) guards
  | .leaf _ _ .uint => next (← `(uintValue (($h).evm.storage $slot))) guards
  | .leaf _ _ .address =>
    let w ← `(($h).evm.storage $slot)
    next (← `(addressValue $w)) (guards.push (← `(AddressClean $w)))
  | .pair _ _ a b =>
    let right ← offset slot a.slots
    loadTree h a slot guards fun va ga => loadTree h b right ga fun vb gb => do
      next (← `(Value.product $va $vb)) gb
  | .sum _ _ f g =>
    let payload ← offset slot 1
    let yes ← loadTree h f payload guards fun v gs => do next (← `(inlValue $(f.ty) $(g.ty) $v)) gs
    let no ← loadTree h g payload guards fun v gs => do next (← `(inrValue $(f.ty) $(g.ty) $v)) gs
    return .branch (← `(($h).evm.storage $slot = Word.zero)) yes no

private def conj (gs : Array Term) : CommandElabM Term :=
  gs.pop.foldrM (fun g acc => `($g ∧ $acc)) gs.back!

private partial def Tree.result : Tree → CommandElabM Term
  | .leaf v gs => if gs.isEmpty then `(Except.ok $v) else do `(guardedResult (decide $(← conj gs)) $v dirtyAddress)
  | .branch c y n => do
    let ry ← y.result
    let rn ← n.result
    `(if $c then $ry else $rn)

private partial def Tree.state (h : Ident) : Tree → CommandElabM Term
  | .leaf _ gs => if gs.isEmpty then `(($h).evm) else do `(guardedState (decide $(← conj gs)) dirtyAddress ($h).evm)
  | .branch c y n => do
    let sy ← y.state h
    let sn ← n.state h
    if sy.raw.structEq sn.raw then return sy
    `(if $c then $sy else $sn)

private partial def Tree.guarded : Tree → Bool
  | .leaf _ gs => !gs.isEmpty
  | .branch _ y n => y.guarded || n.guarded

private partial def Tree.conditions : Tree → Array Term
  | .leaf _ gs => gs
  | .branch c y n => #[c] ++ y.conditions ++ n.conditions

/-- A way to build a value of the node: its sum choices, its leaf words, the value, and the
slot writes in order. -/
private structure Alt where
  path : List String
  vars : Array Ident
  value : Term
  writes : Array (Term × Term)

private partial def alternatives (s : Shape) (slot : Term) : StateT Nat CommandElabM (Array Alt) := do
  match s with
  | .leaf _ _ .unit => return #[⟨[], #[], ← `(Value.unit), #[]⟩]
  | .leaf _ _ kind =>
    let x := mkIdent (Name.mkSimple s!"x{← modifyGet fun n => (n, n + 1)}")
    let v ← match kind with
      | .word => `(Value.word $x)
      | .uint => `(uintValue $x)
      | _ => `(addressValue $x)
    return #[⟨[], #[x], v, #[(slot, x)]⟩]
  | .pair _ _ a b =>
    let right ← offset slot a.slots
    let xs ← alternatives a slot
    let ys ← alternatives b right
    let mut out := #[]
    for x in xs do
      for y in ys do
        out := out.push ⟨x.path ++ y.path, x.vars ++ y.vars, ← `(Value.product $(x.value) $(y.value)),
          x.writes ++ y.writes⟩
    return out
  | .sum _ _ f g =>
    let payload ← offset slot 1
    -- The two alternatives exclude each other, so their words are numbered from the same start.
    let start ← get
    let xs ← alternatives f payload
    let afterF ← get
    set start
    let ys ← alternatives g payload
    modify (max afterF)
    let mut out := #[]
    for x in xs do
      out := out.push ⟨"inl" :: x.path, x.vars, ← `(inlValue $(f.ty) $(g.ty) $(x.value)),
        #[(slot, ← `(Word.zero))] ++ x.writes⟩
    for y in ys do
      out := out.push ⟨"inr" :: y.path, y.vars, ← `(inrValue $(f.ty) $(g.ty) $(y.value)),
        #[(slot, ← `(Word.ofNatModulo 1))] ++ y.writes⟩
    return out

private def lemmas (ts : Array Term) : CommandElabM (Array (TSyntax ``Parser.Tactic.simpLemma)) :=
  ts.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)

/-- Prepare and prove a composite node after its children; `done` holds the types this
command has prepared. -/
private partial def prepareNode (base label : Ident) (s : Shape) (done : Array Expr) :
    CommandElabM (Array Expr) := do
  let (a, b) ← match s with
    | .pair _ _ a b | .sum _ _ a b => pure (a, b)
    | .leaf .. => return done
  let done ← prepareNode base (child label `Left) a done
  let done ← prepareNode base (child label `Right) b done
  if done.contains s.type then return done
  let T := s.ty
  let types ← `([$(a.ty), $(b.ty)])
  let storeImpl := implOf true s
  let writeImpl := implOf false s
  let storeKids ← children base label true s
  let writeKids ← children base label false s
  let writeEv ← `(discharge $(mkIdent (writeImpl ++ `signature)) $types [$writeKids,*])
  let load := child label `Load
  let write := child label `Write
  let store := child label `Store
  elabCommand (← `(solcore_storage_rep at $T as $(child label `Rep) in $base))
  elabCommand (← `(solcore_prepare $(mkIdent (storeImpl ++ `load ++ `definition)):ident as $load in $base
    at $types with evidenceDictionary [$storeKids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (writeImpl ++ `write ++ `definition)):ident as $write in $base
    at $types with evidenceDictionary [$writeKids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (storeImpl ++ `store ++ `definition)):ident as $store in $base
    at $types with evidenceDictionary [$(storeKids.push writeEv),*]))
  let k := mkIdent `k
  let h := mkIdent `h
  let ref ← `(storageRef Sol.Std.std.storage.id $T $k)
  -- The load: one case per tag test and address check.
  let tree ← loadTree h s k #[] fun v gs => pure (.leaf v gs)
  let conds := tree.conditions.foldl (fun acc c => if acc.any (·.raw.structEq c.raw) then acc else acc.push c) #[]
  let names := (List.range conds.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
  let mut extras : Array Term := #[← `(storage_constructed)]
  if tree.guarded then
    extras := extras ++ #[← `(guardedResult), ← `(guardedState), ← `(AddressClean)]
  let mut tac ← `(tactic| solcore_run $load:ident [$(← lemmas (extras ++ names.map (⟨·.raw⟩))),*])
  for (c, n) in (conds.zip names).reverse do
    tac ← `(tactic| (by_cases $n:ident : $c <;> $tac))
  elabCommand (← `(@[solcore_law] theorem $(child load `law) {p : Program} (ext : Program.Extends $base p)
      ($k : Word) ($h : Heap) : CallOutcome (invokeBody p ($(child load `body) p) $(child load `evidence) [$ref]) $h
        $(← tree.result) $(← tree.state h) := by $tac:tactic))
  -- The write and the store: one law per choice of sum alternatives.
  let alts ← (alternatives s k).run' 0
  for alt in alts do
    let suffix := if alts.size == 1 then `law else Name.mkSimple ("law_" ++ "_".intercalate alt.path)
    let state ← alt.writes.foldlM (fun st (slot, w) => `(Evm.sstore $slot $w $st)) (← `(($h).evm))
    let binders ← alt.vars.mapM fun x => `(bracketedBinder| ($x : Word))
    for target in #[write, store] do
      elabCommand (← `(@[solcore_law] theorem $(child target suffix) {p : Program} (ext : Program.Extends $base p)
          ($k : Word) $binders* ($h : Heap) :
          CallOutcome (invokeBody p ($(child target `body) p) $(child target `evidence) [$ref, $(alt.value)]) $h
            (.ok .unit) $state := by solcore_run $target:ident [storage_constructed]))
  return done.push s.type

/-- Prepare `CanStore` and `CanWrite` at a type built from `()`, `word`, `uint256`, `address`,
pairs and `sum`. Each pair and sum in it, children first under `N.Left` and `N.Right`, gets
`N.Load.law`, and `N.Write.law` and `N.Store.law` (`law_inl`, `law_inr_inl`, … per choice of
sum alternatives). -/
syntax "solcore_storage_generic " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_generic at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let e ← liftTermElabM do
      let t ← Term.elabTermAndSynthesize ty (some (mkConst ``TypeSystem.Ty))
      Tactic.loadedTerm (← instantiateMVars t)
    let s ← shapeOf e
    if s matches .leaf .. then throwErrorAt ty "a leaf's storage laws are std's own"
    discard <| prepareNode base name s #[]

-- A pair holding an `Option`-like sum: two nodes, a tag test and an address check.
solcore_storage_generic at (TypeSystem.Ty.product uintTy (sumType addressTy TypeSystem.Ty.unit))
  as UintAndOption

end Solcore.Prove.StdLaws
