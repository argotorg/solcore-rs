import StdProofs.Storage
import StdProofs.Layout

/-! `std/StorageGeneric.sol`: `CanStore` and `CanWrite` at `()`, pairs and `sum`.
`()` has fixed laws. `solcore_storage_generic at T as N` prepares the impls at a type built
from `()`, `word`, `uint256`, `address`, `bool`, pairs and `sum`, children first, and proves each
node's laws from its children's, so a caller runs them without opening a body.
`StorageSize` at `sum` is `solcore_size_sum`'s. `solcore_storage_derived X as N`, or
`solcore_storage_derived X<a, …> as N` at type arguments, gives the laws of a data type's derived
storage impls in its own values, from its representation's; a data type inside it, as a field or
a type argument, takes the laws its own command gave. -/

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
  | unit | word | uint | address | bool

/-- A data type's constructor: its name and its fields. -/
private structure CtorOf (σ : Type) where
  name : String
  fields : List σ

/-- A type with a structural storage impl; each node keeps its loaded type and that type's syntax.
A data type with derived storage impls, at its type arguments, is a node too: it keeps the label of
the laws `solcore_storage_derived` gave it, its constructors and its representation. -/
private inductive Shape where
  | leaf (type : Expr) (ty : Term) (kind : Leaf)
  | pair (type : Expr) (ty : Term) (a b : Shape)
  | sum (type : Expr) (ty : Term) (f g : Shape)
  | data (type : Expr) (ty : Term) (adt : Name) (args : Array Expr) (label : Ident)
      (ctors : Array (CtorOf Shape)) (rep : Shape)

private abbrev Ctor := CtorOf Shape

private def Shape.type : Shape → Expr
  | .leaf e .. | .pair e .. | .sum e .. | .data e .. => e

private def Shape.ty : Shape → Term
  | .leaf _ t _ | .pair _ t .. | .sum _ t .. | .data _ t .. => t

/-- The slots of `StorageSize`: a tag word and the larger payload for `sum`. -/
private def Shape.slots : Shape → Nat
  | .leaf _ _ .unit => 0
  | .leaf .. => 1
  | .pair _ _ a b => a.slots + b.slots
  | .sum _ _ f g => 1 + max f.slots g.slots
  | .data _ _ _ _ _ _ rep => rep.slots

private def leafKind? (e : Expr) : Option Leaf := do
  let_expr TypeSystem.Ty.constructor id := e | none
  if let some b := id.app1? ``TypeSystem.TypeConstructorId.builtin then
    if b.isConstOf ``TypeSystem.BuiltinType.unit then return .unit
    if b.isConstOf ``TypeSystem.BuiltinType.word then return .word
    if b.isConstOf ``TypeSystem.BuiltinType.bool then return .bool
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

/-- `t` of `storage<t>`. -/
private def storageArg? (e : Expr) : Option Expr := do
  let_expr TypeSystem.Ty.application s t := e | none
  let_expr TypeSystem.Ty.constructor id := s | none
  let_expr TypeSystem.TypeConstructorId.declaration d := id | none
  guard (d.isConstOf ``Sol.Std.std.storage.id)
  some t

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- A data type's constructors at type arguments: each one's name and payload types. -/
private def dataConstructors (adt : Name) (args : Array Expr) : CommandElabM (Array (String × Array Expr)) := do
  let sig := mkCIdent (adt ++ `signature)
  let params ← loadedList (← `(($sig).parameters))
  let rows ← loadedList (← `(($sig).constructors.map fun c => (c.name, c.payloadTypes)))
  rows.mapM fun row => do
    let_expr Prod.mk _ _ n tys := row | throwError "expected a constructor of {adt}"
    let some n := getStringValue? n | throwError "expected a constructor name of {adt}"
    let some tys ← liftTermElabM (getListLit? tys) | throwError "expected the fields of {adt}.{n}"
    return (n, tys.map (substituteParameters params args))

private partial def shapeOf (e : Expr) : CommandElabM Shape := do
  let t ← termOf e
  if let some kind := leafKind? e then return .leaf e t kind
  if let some (f, g) := sum? e then return .sum e t (← shapeOf f) (← shapeOf g)
  if let some (adt, args, rep) ← derivedStorage? e then
    let some label ← derivedLabel? e |
      throwError "no derived storage laws for{indentExpr e}\nrun `solcore_storage_derived` for it first"
    let ctors ← (← dataConstructors adt args).mapM fun (n, tys) => do
      return (⟨n, ← tys.toList.mapM shapeOf⟩ : Ctor)
    return .data e t adt args (mkIdent label) ctors (← shapeOf rep)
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
  | .leaf _ _ .bool => if store then `Sol.Std.std.«impl#CanStore<storage(bool),bool>»
      else `Sol.Std.std.«impl#CanWrite<storage(bool),bool>»
  | .pair .. => if store then `Sol.Std.StorageGeneric.«impl#CanStore<storage(($0,$1)),($0,$1)>»
      else `Sol.Std.StorageGeneric.«impl#CanWrite<storage(($0,$1)),($0,$1)>»
  | .sum .. => if store then `Sol.Std.StorageGeneric.«impl#CanStore<storage(sum($0,$1)),sum($0,$1)>»
      else `Sol.Std.StorageGeneric.«impl#CanWrite<storage(sum($0,$1)),sum($0,$1)>»
  | .data _ _ adt .. => adt ++ if store then `«impl#CanStore» else `«impl#CanWrite»

mutual
/-- The impl evidence a node's impl takes, in its `where` order: for a pair the first
component's capability and size and the second's capability, for a sum both capabilities, for a
data type at type arguments the premises of its derived impl, each argument's capability or size. -/
private partial def children (base label : Ident) (store : Bool) : Shape → CommandElabM (Array Term)
  | .leaf .. => return #[]
  | .pair _ _ a b => do
    let size ← layoutFor base (child label `LeftSize) a.type
    return #[← evidence base (child label `Left) store a, ← `(Layout.member $(child size `layout)),
      ← evidence base (child label `Right) store b]
  | .sum _ _ f g => return #[← evidence base (child label `Left) store f,
      ← evidence base (child label `Right) store g]
  | s@(.data _ _ _ args ..) => do
    let impl := implOf store s
    (← whereSubjects impl args).mapIdxM fun i (trait, subject) => do
      let arg := child label (.mkSimple s!"Arg{i}")
      if trait == `Sol.Std.std.StorageSize then
        let size ← layoutFor base (child arg `Size) subject
        `(Layout.member $(child size `layout))
      else
        let some t := storageArg? subject | throwError "expected a premise at `storage<a>` in {impl}"
        evidence base arg (trait == `Sol.Std.std.CanStore) (← shapeOf t)

private partial def evidence (base label : Ident) (store : Bool) (s : Shape) : CommandElabM Term := do
  let sig := mkIdent (implOf store s ++ `signature)
  match s with
  | .leaf .. => `(discharge $sig [] [])
  | .pair _ _ a b | .sum _ _ a b => `(discharge $sig [$(a.ty), $(b.ty)] [$(← children base label store s),*])
  | .data _ _ _ args .. => `(discharge $sig [$(← args.mapM termOf),*] [$(← children base label store s),*])
end

private def offset (slot : Term) (n : Nat) : CommandElabM Term :=
  if n == 0 then `(Word.add $slot Word.zero)
  else `(Word.add $slot (Word.ofNatModulo $(Syntax.mkNumLit (toString n))))

/-- What a load returns: a tag test per sum, and at each outcome the value and the address
checks on its path. As in the body, a tag word other than 0 reads the `inr` payload. -/
private inductive Tree where
  | leaf (value : Term) (guards : Array Term)
  | branch (cond : Term) (yes no : Tree)

/-- The constructor that a representation's sum choices select, and the choices left for its
fields. `Generic`'s representation of `n` constructors takes `inr` `i` times and then `inl` for the
`i`th, and `inr` `n - 1` times for the last; a constructor's fields nest as pairs to the right,
none is `()` and one is the field itself. -/
private def ctorOf (ctors : Array Ctor) : Nat → List String → Option (Ctor × List String)
  | i, path => if i + 1 ≥ ctors.size then ctors[i]?.map (·, path) else match path with
    | "inl" :: rest => ctors[i]?.map (·, rest)
    | "inr" :: rest => ctorOf ctors (i + 1) rest
    | _ => none

/-- `N.C f…`, the value of constructor `C` of the data type whose laws are labelled `N`. -/
private def constructorTerm (name : Ident) (c : Ctor) (fs : List Term) : CommandElabM Term := do
  let f := child name (.mkSimple c.name)
  if fs.isEmpty then `($f) else `($f $(fs.toArray)*)

/-- A field's value, from its share of the sum choices and the leaf words, in the order the
representation's walk meets them. A data type field takes its constructor's choices, then its
fields'. -/
private partial def fieldValue (s : Shape) : StateT (List String × List Term) CommandElabM Term := do
  match s with
  | .leaf _ _ .unit => `(Value.unit)
  | .leaf _ _ kind =>
    let (path, w :: words) ← get | throwError "a leaf without its word"
    set (path, words)
    match kind with
    | .word => `(Value.word $w)
    | .uint => `(uintValue $w)
    | .bool => `(Value.bool $w)
    | _ => `(addressValue $w)
  | .pair _ _ a b => do
    let va ← fieldValue a
    `(Value.product $va $(← fieldValue b))
  | .sum _ _ f g => do
    let (choice :: path, words) ← get | throwError "a sum without its choice"
    set (path, words)
    if choice == "inl" then `(inlValue $(f.ty) $(g.ty) $(← fieldValue f))
    else `(inrValue $(f.ty) $(g.ty) $(← fieldValue g))
  | .data _ _ _ _ label ctors _ => do
    let (path, words) ← get
    let some (c, rest) := ctorOf ctors 0 path | throwError "no constructor of {label} at the choices {path}"
    set (rest, words)
    constructorTerm label c (← c.fields.mapM fieldValue)

/-- The data type's value `N.C f…` at a representation's sum choices and leaf words. -/
private def ctorValue (name : Ident) (ctors : Array Ctor) (path : List String) (words : List Term) :
    CommandElabM (Ctor × List String × Term) := do
  let some (c, rest) := ctorOf ctors 0 path | throwError "no constructor at the choices {path}"
  let fs ← (c.fields.mapM fieldValue).run' (rest, words)
  return (c, rest, ← constructorTerm name c fs)

/-- A load's cases, keeping each outcome's sum choices and leaf words. A `bool`'s word is
`tobool`'s test; a data type's are its representation's. -/
private partial def loadPaths (h : Ident) (s : Shape) (slot : Term) (path : Array String)
    (words guards : Array Term) (next : Array String → Array Term → Array Term → CommandElabM Tree) :
    CommandElabM Tree := do
  match s with
  | .leaf _ _ .unit => next path words guards
  | .leaf _ _ .address =>
    let w ← `(($h).evm.storage $slot)
    next path (words.push w) (guards.push (← `(AddressClean $w)))
  | .leaf _ _ .bool => next path (words.push (← `(decide (($h).evm.storage $slot ≠ Word.zero)))) guards
  | .leaf .. => next path (words.push (← `(($h).evm.storage $slot))) guards
  | .pair _ _ a b =>
    let right ← offset slot a.slots
    loadPaths h a slot path words guards fun p ws gs => loadPaths h b right p ws gs next
  | .sum _ _ f g =>
    let payload ← offset slot 1
    let yes ← loadPaths h f payload (path.push "inl") words guards next
    let no ← loadPaths h g payload (path.push "inr") words guards next
    return .branch (← `(($h).evm.storage $slot = Word.zero)) yes no
  | .data _ _ _ _ _ _ rep => loadPaths h rep slot path words guards next

private partial def loadTree (h : Ident) (s : Shape) (slot : Term) (guards : Array Term)
    (next : Term → Array Term → CommandElabM Tree) : CommandElabM Tree := do
  match s with
  | .leaf _ _ .unit => next (← `(Value.unit)) guards
  | .leaf _ _ .word => next (← `(Value.word (($h).evm.storage $slot))) guards
  | .leaf _ _ .uint => next (← `(uintValue (($h).evm.storage $slot))) guards
  | .leaf _ _ .address =>
    let w ← `(($h).evm.storage $slot)
    next (← `(addressValue $w)) (guards.push (← `(AddressClean $w)))
  | .leaf _ _ .bool => next (← `(Value.bool (decide (($h).evm.storage $slot ≠ Word.zero)))) guards
  | .pair _ _ a b =>
    let right ← offset slot a.slots
    loadTree h a slot guards fun va ga => loadTree h b right ga fun vb gb => do
      next (← `(Value.product $va $vb)) gb
  | .sum _ _ f g =>
    let payload ← offset slot 1
    let yes ← loadTree h f payload guards fun v gs => do next (← `(inlValue $(f.ty) $(g.ty) $v)) gs
    let no ← loadTree h g payload guards fun v gs => do next (← `(inrValue $(f.ty) $(g.ty) $v)) gs
    return .branch (← `(($h).evm.storage $slot = Word.zero)) yes no
  | .data _ _ _ _ label ctors rep =>
    loadPaths h rep slot #[] #[] guards fun path words gs => do
      let (_, _, v) ← ctorValue label ctors path.toList words.toList
      next v gs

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

/-- A way to build a value of the node: its sum choices, its leaf variables (a word, or a `bool`'s
flag) and their types, the value, and the slot writes in order. -/
private structure Alt where
  path : List String
  vars : Array Ident
  types : Array Term
  value : Term
  writes : Array (Term × Term)

private partial def alternatives (s : Shape) (slot : Term) : StateT Nat CommandElabM (Array Alt) := do
  match s with
  | .leaf _ _ .unit => return #[⟨[], #[], #[], ← `(Value.unit), #[]⟩]
  | .leaf _ _ kind =>
    let x := mkIdent (Name.mkSimple s!"x{← modifyGet fun n => (n, n + 1)}")
    let v ← match kind with
      | .word => `(Value.word $x)
      | .uint => `(uintValue $x)
      | .bool => `(Value.bool $x)
      | _ => `(addressValue $x)
    if kind matches .bool then return #[⟨[], #[x], #[← `(Bool)], v, #[(slot, ← `(flagWord $x))]⟩]
    return #[⟨[], #[x], #[← `(Word)], v, #[(slot, x)]⟩]
  | .pair _ _ a b =>
    let right ← offset slot a.slots
    let xs ← alternatives a slot
    let ys ← alternatives b right
    let mut out := #[]
    for x in xs do
      for y in ys do
        out := out.push ⟨x.path ++ y.path, x.vars ++ y.vars, x.types ++ y.types,
          ← `(Value.product $(x.value) $(y.value)), x.writes ++ y.writes⟩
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
      out := out.push ⟨"inl" :: x.path, x.vars, x.types, ← `(inlValue $(f.ty) $(g.ty) $(x.value)),
        #[(slot, ← `(Word.zero))] ++ x.writes⟩
    for y in ys do
      out := out.push ⟨"inr" :: y.path, y.vars, y.types, ← `(inrValue $(f.ty) $(g.ty) $(y.value)),
        #[(slot, ← `(Word.ofNatModulo 1))] ++ y.writes⟩
    return out
  | .data _ _ _ _ label ctors rep =>
    -- The representation's ways, each valued as the data type's constructor.
    (← alternatives rep slot).mapM fun x => do
      let (_, _, v) ← ctorValue label ctors x.path (x.vars.toList.map (⟨·.raw⟩))
      return { x with value := v }

private def lemmas (ts : Array Term) : CommandElabM (Array (TSyntax ``Parser.Tactic.simpLemma)) :=
  ts.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)

private def binders (alt : Alt) : CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  (alt.vars.zip alt.types).mapM fun (x, t) => `(bracketedBinder| ($x : $t))

/-- Prepare and prove a composite node after its children; `done` holds the types this
command has prepared. A data type's laws are its own command's. -/
private partial def prepareNode (base label : Ident) (s : Shape) (done : Array Expr) :
    CommandElabM (Array Expr) := do
  let (a, b) ← match s with
    | .pair _ _ a b | .sum _ _ a b => pure (a, b)
    | .leaf .. | .data .. => return done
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
    let binders ← binders alt
    for target in #[write, store] do
      elabCommand (← `(@[solcore_law] theorem $(child target suffix) {p : Program} (ext : Program.Extends $base p)
          ($k : Word) $binders* ($h : Heap) :
          CallOutcome (invokeBody p ($(child target `body) p) $(child target `evidence) [$ref, $(alt.value)]) $h
            (.ok .unit) $state := by solcore_run $target:ident [storage_constructed]))
  return done.push s.type

/-- Prepare `CanStore` and `CanWrite` at a type built from `()`, `word`, `uint256`, `address`,
`bool`, pairs, `sum` and data types whose laws `solcore_storage_derived` gave. Each pair and sum in
it, children first under `N.Left` and `N.Right`, gets `N.Load.law`, and `N.Write.law` and
`N.Store.law` (`law_inl`, `law_inr_inl`, … per choice of sum alternatives). -/
syntax "solcore_storage_generic " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_generic at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let e ← liftTermElabM do
      let t ← Term.elabTermAndSynthesize ty (some (mkConst ``TypeSystem.Ty))
      Tactic.loadedTerm (← instantiateMVars t)
    let s ← shapeOf e
    if s matches .leaf .. then throwErrorAt ty "a leaf's storage laws are std's own"
    if s matches .data .. then throwErrorAt ty "a data type's storage laws are `solcore_storage_derived`'s"
    discard <| prepareNode base name s #[]

-- A pair holding an `Option`-like sum: two nodes, a tag test and an address check.
solcore_storage_generic at (TypeSystem.Ty.product uintTy (sumType addressTy TypeSystem.Ty.unit))
  as UintAndOption

/-- A type as `solcore_storage_derived` names it: a loaded data type `X`, or `X<a, …>` at type
arguments; std's `uint256` and `address` by those names; `word`; `bool`; or a `TypeSystem.Ty` in
parentheses. Write `> >`, not `>>`, to close two argument lists. -/
declare_syntax_cat solcore_storage_type
syntax ident : solcore_storage_type
syntax ident "<" solcore_storage_type,+ ">" : solcore_storage_type
syntax "(" term ")" : solcore_storage_type

/-- The loaded type a `solcore_storage_type` names. -/
private partial def storageType (stx : TSyntax `solcore_storage_type) : TermElabM Expr := do
  match stx with
  | `(solcore_storage_type| ($t:term)) =>
    Tactic.loadedTerm (← instantiateMVars (← Term.elabTermAndSynthesize t (some (mkConst ``TypeSystem.Ty))))
  | `(solcore_storage_type| $x:ident) => named x #[]
  | `(solcore_storage_type| $x:ident < $args,* >) => named x (← args.getElems.mapM storageType)
  | _ => throwUnsupportedSyntax
where
  named (x : Ident) (args : Array Expr) : TermElabM Expr := do
    let builtin (b : Name) := mkApp (mkConst ``TypeSystem.Ty.constructor)
      (mkApp (mkConst ``TypeSystem.TypeConstructorId.builtin) (mkConst b))
    if args.isEmpty && x.getId == `word then return builtin ``TypeSystem.BuiltinType.word
    if args.isEmpty && x.getId == `bool then return builtin ``TypeSystem.BuiltinType.bool
    let std := `Sol.Std.std ++ x.getId ++ `id
    let id ← if (← resolveGlobalName (x.getId ++ `id)).isEmpty && (← getEnv).contains std then pure std
      else realizeGlobalConstNoOverloadWithInfo (mkIdentFrom x (x.getId ++ `id))
    let head := mkApp (mkConst ``TypeSystem.Ty.constructor)
      (mkApp (mkConst ``TypeSystem.TypeConstructorId.declaration) (mkConst id))
    return args.foldl (mkApp2 (mkConst ``TypeSystem.Ty.application)) head

/-- Laws for the storage impls the compiler derives for a data type `X`, or `X<a, …>` at type
arguments (`X.impl#StorageSize`, `X.impl#CanStore`, `X.impl#CanWrite`), in `X`'s own values. Its
representation is built from `()`, `word`, `uint256`, `address`, `bool`, pairs, `sum` and data types
this command has already been run for, at their arguments; its pairs and sums are prepared as
`solcore_storage_generic` does, under `N.Rep`. It gives:
- `N.C`, the value of each constructor `C` from its fields' values;
- `N.To.law` and `N.From.law` for `X.impl#Generic`, one per constructor and choice of its
  fields' sums (`law_C`, `law_C_inl`, …) when there are several;
- `N.Load.law`, and `N.Write.law`, `N.Store.law` and `N.Assign.law` (std's `Assign` at
  `storage<X>`), one per constructor and choice as above;
- `N.Size.law`, `X`'s derived size, through `layoutFor`.

A data type that holds another one, as a field or a type argument, comes after it. The base is the
library that loads `X`, unless `in` names another. -/
syntax "solcore_storage_derived " solcore_storage_type " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_derived $ty as $name $[in $base]?) => do
    let e ← liftTermElabM (storageType ty)
    let (head, args) := typeSpine e
    let some id := (do
        let_expr TypeSystem.Ty.constructor c := head | none
        let_expr TypeSystem.TypeConstructorId.declaration d := c | none
        d.constName?) | throwErrorAt ty "{e} is not a loaded data type"
    let x := id.getPrefix
    unless ((← getEnv).find? (x ++ `signature)).any (·.type.isConstOf ``ProgramDataSignature) do
      throwErrorAt ty "{x} is not a loaded data type"
    let params ← loadedList (← `(($(mkCIdent (x ++ `signature))).parameters))
    unless params.size == args.size do
      throwErrorAt ty "{x} has {params.size} type parameters, and {args.size} type arguments are given"
    let base ← match base with
      | some b => pure b
      | none => do
        let libs := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf id)
        let some lib := libs.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
          | throwErrorAt ty "no loaded library owns {id}"
        pure (mkIdent lib.program)
    let some (_, _, rep) ← derivedStorage? e | throwErrorAt ty "{x} has no derived storage impls"
    let s ← shapeOf rep
    let rows ← dataConstructors x args
    let ctors ← rows.mapM fun (n, tys) => do return (⟨n, ← tys.toList.mapM shapeOf⟩ : Ctor)
    let T ← termOf e
    let k := mkIdent `k
    let h := mkIdent `h
    -- The constructors' values, at the instantiation the evaluator builds.
    let substitution ← (params.zip args).mapM fun (p, a) => do `(($(← termOf p), $(← termOf a)))
    for ((c, tys), i) in rows.zipIdx do
      let fs := (List.range tys.size).toArray.map fun j => mkIdent (Name.mkSimple s!"f{j}")
      let index := Syntax.mkNumLit (toString i)
      let value ← `(Value.constructed
        ⟨⟨$(mkCIdent id), $index⟩, [$substitution,*], [$(← tys.mapM termOf),*], $T⟩ [$fs,*])
      let type ← fs.foldrM (fun _ acc => `(Value → $acc)) (← `(Value))
      let body ← if fs.isEmpty then pure value else `(fun $fs* => $value)
      elabCommand (← `(solcore_data $(child name (.mkSimple c)) : $type := $body))
    if s matches .pair .. | .sum .. then discard <| prepareNode base (child name `Rep) s #[]
    discard <| layoutFor base (child name `Size) e
    let impl (t : Name) (m : Name) := mkIdent (x ++ t ++ m ++ `definition)
    -- At type arguments, each impl takes its premises' evidence, as a data type that holds it does.
    let self : Shape := .data e T x args name ctors s
    let storeKids ← children base name true self
    let writeKids ← children base name false self
    let canWrite ← evidence base name false self
    let types : Option Term ← if args.isEmpty then pure none else some <$> `([$(← args.mapM termOf),*])
    let dict (kids : Array Term) : CommandElabM (Option Term) := do
      if args.isEmpty then return none
      return some (← `(evidenceDictionary [$kids,*]))
    let to := child name `To
    let «from» := child name `From
    let load := child name `Load
    let write := child name `Write
    let store := child name `Store
    let assign := child name `Assign
    elabCommand (← `(solcore_prepare $(impl `«impl#Generic» `to):ident as $to in $base $[at $types]?))
    elabCommand (← `(solcore_prepare $(impl `«impl#Generic» `from):ident as $«from» in $base $[at $types]?))
    elabCommand (← `(solcore_prepare $(impl `«impl#CanStore» `load):ident as $load in $base $[at $types]?
      $[with $(← dict storeKids)]?))
    elabCommand (← `(solcore_prepare $(impl `«impl#CanWrite» `write):ident as $write in $base $[at $types]?
      $[with $(← dict writeKids)]?))
    elabCommand (← `(solcore_prepare $(impl `«impl#CanStore» `store):ident as $store in $base $[at $types]?
      with evidenceDictionary [$(storeKids.push canWrite),*]))
    let assignDef := mkIdent `Sol.Std.std.«impl#Assign<$0,$1>».assign.definition
    elabCommand (← `(solcore_prepare $assignDef:ident as $assign in $base
      at [TypeSystem.Ty.nominal Sol.Std.std.storage.id [$T], $T] with evidenceDictionary [$canWrite]))
    let ref ← `(storageRef Sol.Std.std.storage.id $T $k)
    -- `Generic.to` and `from`, and the writes: one law per constructor and choice of its sums.
    let alts ← (alternatives s k).run' 0
    for alt in alts do
      let (c, rest, v) ← ctorValue name ctors alt.path (alt.vars.toList.map (⟨·.raw⟩))
      let suffix := if alts.size == 1 then `law else Name.mkSimple ("law_" ++ "_".intercalate (c.name :: rest))
      let binders ← binders alt
      elabCommand (← `(@[solcore_law] theorem $(child to suffix) {p : Program} (ext : Program.Extends $base p)
          $binders* ($h : Heap) : CallOutcome (invokeBody p ($(child to `body) p) $(child to `evidence)
            [$(alt.value)]) $h (.ok $v) ($h).evm := by solcore_run $to:ident))
      elabCommand (← `(@[solcore_law] theorem $(child «from» suffix) {p : Program} (ext : Program.Extends $base p)
          $binders* ($h : Heap) : CallOutcome (invokeBody p ($(child «from» `body) p) $(child «from» `evidence)
            [$v]) $h (.ok $(alt.value)) ($h).evm := by solcore_run $«from»:ident))
      let state ← alt.writes.foldlM (fun st (slot, w) => `(Evm.sstore $slot $w $st)) (← `(($h).evm))
      let writeTac ← `(tactic| (simp only [storageRef]; solcore_run $write:ident [storage_constructed $(s.ty)]))
      for (target, tac) in #[(write, writeTac), (store, ← `(tactic| solcore_run $store:ident)),
          (assign, ← `(tactic| solcore_run $assign:ident))] do
        elabCommand (← `(@[solcore_law] theorem $(child target suffix) {p : Program}
            (ext : Program.Extends $base p) ($k : Word) $binders* ($h : Heap) :
            CallOutcome (invokeBody p ($(child target `body) p) $(child target `evidence) [$ref, $v]) $h
              (.ok .unit) $state := by $tac:tactic))
    -- The load: one case per tag test and address check, each giving a constructor's value.
    let tree ← loadPaths h s k #[] #[] #[] fun path words guards => do
      let (_, _, v) ← ctorValue name ctors path.toList words.toList
      return .leaf v guards
    let conds := tree.conditions.foldl (fun acc c => if acc.any (·.raw.structEq c.raw) then acc else acc.push c) #[]
    let names := (List.range conds.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
    let mut extras : Array Term := #[← `(storage_constructed $(s.ty))]
    if tree.guarded then
      extras := extras ++ #[← `(guardedResult), ← `(guardedState), ← `(AddressClean)]
    let mut tac ← `(tactic| solcore_run $load:ident [$(← lemmas (extras ++ names.map (⟨·.raw⟩))),*])
    for (c, n) in (conds.zip names).reverse do
      tac ← `(tactic| (by_cases $n:ident : $c <;> $tac))
    elabCommand (← `(@[solcore_law] theorem $(child load `law) {p : Program} (ext : Program.Extends $base p)
        ($k : Word) ($h : Heap) : CallOutcome (invokeBody p ($(child load `body) p) $(child load `evidence) [$ref]) $h
          $(← tree.result) $(← tree.state h) := by (simp only [storageRef]; $tac:tactic)))
    rememberDerived e ((← getCurrNamespace) ++ name.getId)

/-! `StorageType` at `()`, pairs and `sum`, and `storeGeneric`/`loadGeneric`. `StorageType` takes a
raw slot word and has impls at `()`, `word`, `uint256`, `bytes32`, `address`, pairs and `sum`, with
the layout of `CanStore`. `solcore_storage_type_laws at T as N` proves each pair and sum node of `T`
(built from `()`, `word`, `uint256`, `address`, pairs and `sum`), children first, as
`solcore_storage_generic` does: `N.TypeLoad.law`, and `N.TypeStore.law` per choice of sum
alternatives. `solcore_storage_generic_fns X as N` does so at the `Generic` representation of a
data type `X` with derived storage laws (`solcore_storage_derived`, run first), and proves
`storeGeneric` and `loadGeneric` at `X` in `X`'s own values: `N.StoreGeneric.law` per constructor
and choice, and `N.LoadGeneric.law`. -/

solcore_prepare Sol.Std.StorageGeneric.«impl#StorageType<()>».load.definition as UnitType.Load
solcore_prepare Sol.Std.StorageGeneric.«impl#StorageType<()>».store.definition as UnitType.Store

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- `StorageType<()>.load` returns `()` and reads nothing. -/
@[solcore_law] theorem UnitType.Load.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitType.Load.body p) [] [.word k]) h (.ok .unit) h.evm := by
  solcore_run UnitType.Load

/-- `StorageType<()>.store` leaves the state. -/
@[solcore_law] theorem UnitType.Store.law (k : Word) (h : Heap) :
    CallOutcome (invokeBody p (UnitType.Store.body p) [] [.word k, .unit]) h (.ok .unit) h.evm := by
  solcore_run UnitType.Store
end

/-- The `StorageType` impl at a node; `bool` and data types have none. -/
private def typeImplOf? : Shape → Option Name
  | .leaf _ _ .unit => some `Sol.Std.StorageGeneric.«impl#StorageType<()>»
  | .leaf _ _ .word => some `Sol.Std.std.«impl#StorageType<word>»
  | .leaf _ _ .uint => some `Sol.Std.std.«impl#StorageType<uint256>»
  | .leaf _ _ .address => some `Sol.Std.std.«impl#StorageType<address>»
  | .leaf _ _ .bool => none
  | .pair .. => some `Sol.Std.StorageGeneric.«impl#StorageType<($0,$1)>»
  | .sum .. => some `Sol.Std.StorageGeneric.«impl#StorageType<sum($0,$1)>»
  | .data .. => none

mutual
/-- The impl evidence a `StorageType` node's impl takes, in its `where` order: for a pair the first
component's `StorageType` and size and the second's `StorageType`, for a sum both. -/
private partial def typeChildren (base label : Ident) : Shape → CommandElabM (Array Term)
  | .pair _ _ a b => do
    let size ← layoutFor base (child label `LeftSize) a.type
    return #[← typeEvidenceOf base (child label `Left) a, ← `(Layout.member $(child size `layout)),
      ← typeEvidenceOf base (child label `Right) b]
  | .sum _ _ f g => return #[← typeEvidenceOf base (child label `Left) f, ← typeEvidenceOf base (child label `Right) g]
  | _ => return #[]

/-- The `StorageType` evidence of a node. -/
private partial def typeEvidenceOf (base label : Ident) (s : Shape) : CommandElabM Term := do
  let some impl := typeImplOf? s | throwError "no StorageType impl at{indentExpr s.type}"
  let sig := mkIdent (impl ++ `signature)
  match s with
  | .pair _ _ a b | .sum _ _ a b => `(discharge $sig [$(a.ty), $(b.ty)] [$(← typeChildren base label s),*])
  | _ => `(discharge $sig [] [])
end

/-- Prepare and prove a `StorageType` node after its children. -/
private partial def prepareTypeNode (base label : Ident) (s : Shape) (done : Array Expr) :
    CommandElabM (Array Expr) := do
  let (a, b) ← match s with
    | .pair _ _ a b | .sum _ _ a b => pure (a, b)
    | .leaf .. => do
      if (typeImplOf? s).isNone then throwError "no StorageType impl at{indentExpr s.type}"
      return done
    | .data .. => throwError "no StorageType impl at the data type{indentExpr s.type}"
  let done ← prepareTypeNode base (child label `Left) a done
  let done ← prepareTypeNode base (child label `Right) b done
  if done.contains s.type then return done
  let some impl := typeImplOf? s | throwError "no StorageType impl at{indentExpr s.type}"
  let types ← `([$(a.ty), $(b.ty)])
  let kids ← typeChildren base label s
  let load := child label `TypeLoad
  let store := child label `TypeStore
  elabCommand (← `(solcore_prepare $(mkIdent (impl ++ `load ++ `definition)):ident as $load in $base
    at $types with evidenceDictionary [$kids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (impl ++ `store ++ `definition)):ident as $store in $base
    at $types with evidenceDictionary [$kids,*]))
  let k := mkIdent `k
  let h := mkIdent `h
  let tree ← loadTree h s k #[] fun v gs => pure (.leaf v gs)
  let conds := tree.conditions.foldl (fun acc c => if acc.any (·.raw.structEq c.raw) then acc else acc.push c) #[]
  let names := (List.range conds.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
  let mut extras : Array Term := #[]
  if tree.guarded then
    extras := extras ++ #[← `(guardedResult), ← `(guardedState), ← `(AddressClean)]
  let mut tac ← `(tactic| solcore_run $load:ident [$(← lemmas (extras ++ names.map (⟨·.raw⟩))),*])
  for (c, n) in (conds.zip names).reverse do
    tac ← `(tactic| (by_cases $n:ident : $c <;> $tac))
  elabCommand (← `(@[solcore_law] theorem $(child load `law) {p : Program} (ext : Program.Extends $base p)
      ($k : Word) ($h : Heap) : CallOutcome (invokeBody p ($(child load `body) p) $(child load `evidence) [.word $k]) $h
        $(← tree.result) $(← tree.state h) := by $tac:tactic))
  let alts ← (alternatives s k).run' 0
  for alt in alts do
    let suffix := if alts.size == 1 then `law else Name.mkSimple ("law_" ++ "_".intercalate alt.path)
    let state ← alt.writes.foldlM (fun st (slot, w) => `(Evm.sstore $slot $w $st)) (← `(($h).evm))
    let binders ← binders alt
    elabCommand (← `(@[solcore_law] theorem $(child store suffix) {p : Program} (ext : Program.Extends $base p)
        ($k : Word) $binders* ($h : Heap) :
        CallOutcome (invokeBody p ($(child store `body) p) $(child store `evidence) [.word $k, $(alt.value)]) $h
          (.ok .unit) $state := by solcore_run $store:ident))
  return done.push s.type

syntax "solcore_storage_type_laws " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_type_laws at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let e ← liftTermElabM do
      let t ← Term.elabTermAndSynthesize ty (some (mkConst ``TypeSystem.Ty))
      Tactic.loadedTerm (← instantiateMVars t)
    let s ← shapeOf e
    if s matches .leaf .. then throwErrorAt ty "a leaf's StorageType laws are std's own"
    discard <| prepareTypeNode base name s #[]

-- A pair of a word and a `sum` of an address and `()`: two nodes, a tag test and an address check.
solcore_storage_type_laws at (TypeSystem.Ty.product (TypeSystem.Ty.constructor (.builtin .word))
  (sumType addressTy TypeSystem.Ty.unit)) as WordAndOption

syntax "solcore_storage_generic_fns " solcore_storage_type " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_generic_fns $ty as $name $[in $base]?) => do
    let e ← liftTermElabM (storageType ty)
    let some (adt, args, rep) ← derivedStorage? e | throwErrorAt ty "{e} has no derived storage impls"
    let some label ← derivedLabel? e |
      throwErrorAt ty "no derived storage laws for{indentExpr e}\nrun `solcore_storage_derived` for it first"
    let base ← match base with
      | some b => pure b
      | none => do
        let libs := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf adt)
        let some lib := libs.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
          | throwErrorAt ty "no loaded library owns {adt}"
        pure (mkIdent lib.program)
    let s ← shapeOf rep
    let ctors ← (← dataConstructors adt args).mapM fun (n, tys) => do
      return (⟨n, ← tys.toList.mapM shapeOf⟩ : Ctor)
    let labelId := mkIdent label
    discard <| prepareTypeNode base (child name `Rep) s #[]
    let repEv ← typeEvidenceOf base (child name `Rep) s
    let T ← termOf e
    let R := s.ty
    let genericEv ← `(discharge $(mkIdent (adt ++ `«impl#Generic» ++ `signature)) [$(← args.mapM termOf),*] [])
    let storeG := child name `StoreGeneric
    let loadG := child name `LoadGeneric
    elabCommand (← `(solcore_prepare Sol.Std.StorageGeneric.storeGeneric.definition as $storeG in $base
      at [$T, $R] with evidenceDictionary [$genericEv, $repEv]))
    elabCommand (← `(solcore_prepare Sol.Std.StorageGeneric.loadGeneric.definition as $loadG in $base
      at [$T, $R] with evidenceDictionary [$genericEv, $repEv]))
    let k := mkIdent `k
    let h := mkIdent `h
    let alts ← (alternatives s k).run' 0
    for alt in alts do
      let (c, rest, v) ← ctorValue labelId ctors alt.path (alt.vars.toList.map (⟨·.raw⟩))
      let suffix := if alts.size == 1 then `law else Name.mkSimple ("law_" ++ "_".intercalate (c.name :: rest))
      let state ← alt.writes.foldlM (fun st (slot, w) => `(Evm.sstore $slot $w $st)) (← `(($h).evm))
      let binders ← binders alt
      elabCommand (← `(@[solcore_law] theorem $(child storeG suffix) {p : Program} (ext : Program.Extends $base p)
          ($k : Word) $binders* ($h : Heap) :
          CallOutcome (applyFunction p $(child storeG `instantiation) $(child storeG `evidence) [.word $k, $v]) $h
            (.ok .unit) $state := by solcore_run $storeG:ident))
    let tree ← loadPaths h s k #[] #[] #[] fun path words guards => do
      let (_, _, v) ← ctorValue labelId ctors path.toList words.toList
      return .leaf v guards
    let conds := tree.conditions.foldl (fun acc c => if acc.any (·.raw.structEq c.raw) then acc else acc.push c) #[]
    let names := (List.range conds.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
    let mut extras : Array Term := #[]
    if tree.guarded then
      extras := extras ++ #[← `(guardedResult), ← `(guardedState), ← `(AddressClean)]
    let mut tac ← `(tactic| solcore_run $loadG:ident [$(← lemmas (extras ++ names.map (⟨·.raw⟩))),*])
    for (c, n) in (conds.zip names).reverse do
      tac ← `(tactic| (by_cases $n:ident : $c <;> $tac))
    elabCommand (← `(@[solcore_law] theorem $(child loadG `law) {p : Program} (ext : Program.Extends $base p)
        ($k : Word) ($h : Heap) :
        CallOutcome (applyFunction p $(child loadG `instantiation) $(child loadG `evidence) [.word $k]) $h
          $(← tree.result) $(← tree.state h) := by $tac:tactic))

end Solcore.Prove.StdLaws
