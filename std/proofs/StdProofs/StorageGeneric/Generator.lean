import StdProofs.StorageGeneric.Unit
import StdProofs.Layout

/-! The generator of storage laws at composite types: it prepares std's storage impls at a type's
pairs, `sum`s and data types and proves each node's laws from its children's, so a caller runs
them without opening a body.

Commands (each documented at its syntax below):
- `solcore_storage_generic at T as N`: `CanStore` and `CanWrite` at each pair and `sum` of `T`;
- `solcore_storage_derived X as N`: the compiler's derived storage impls of a data type, in `X`'s
  own values;
- `solcore_storage_type_laws at T as N`: `StorageType` at each pair and `sum` of `T`;
- `solcore_storage_generic_fns X as N`: `storeGeneric` and `loadGeneric` at a data type `X`.

How it works, in the order of this file:
1. A type becomes a `Shape`: a tree of leaves (`()`, `word`, `uint256`, `address`, `bool`), pairs,
   `sum`s and data types, the last with their constructors and `Generic` representation.
2. `implOf` and `evidence` name a node's impl and the evidence it takes, children first.
3. A load's outcome is a `Tree` (`loadTree`): a branch per tag test, and at each leaf the value
   read and the address checks on its path. A write's cases are `alternatives`: one per choice of
   `sum` alternatives, with the leaf variables and the slot writes in order.
4. `mkLoadLaw` and `writeCases` turn those into statements; `mkLaw` writes every theorem, so all
   generated laws share one form: `{p} (ext : Program.Extends base p) binders… (h : Heap) :
   CallOutcome (call) h result state`. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Project.Entry (field)

/-! ## Derived laws by type

`solcore_storage_derived` records the label of a data type's laws at its type arguments, so a data
type that holds it, as a field or a type argument, finds them. -/

/-- The data types at an instance whose derived storage laws `solcore_storage_derived` gave, and
the label of those laws. -/
private structure KnownDerived where
  type : Expr
  label : Name

private initialize derivedLabels : SimplePersistentEnvExtension KnownDerived (Array KnownDerived) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[] }

def rememberDerived (ty : Expr) (label : Name) : CommandElabM Unit :=
  modifyEnv (derivedLabels.addEntry · ⟨ty, label⟩)

def derivedLabel? (ty : Expr) : CommandElabM (Option Name) := do
  return (derivedLabels.getState (← getEnv)).find? (·.type == ty) |>.map (·.label)

/-! ## Shapes -/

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

mutual
private partial def shapeOf (e : Expr) : CommandElabM Shape := do
  let t ← loadedSyntax e
  if let some kind := leafKind? e then return .leaf e t kind
  if let some (f, g) := sum? e then return .sum e t (← shapeOf f) (← shapeOf g)
  if let some (adt, args, rep) ← derivedStorage? e then
    let some label ← derivedLabel? e |
      throwError "no derived storage laws for{indentExpr e}\nrun `solcore_storage_derived` for it first"
    return .data e t adt args (mkIdent label) (← ctorShapes adt args) (← shapeOf rep)
  let_expr TypeSystem.Ty.product a b := e | throwError "no structural storage impl for{indentExpr e}"
  return .pair e t (← shapeOf a) (← shapeOf b)

/-- A data type's constructors at type arguments, each with its fields' shapes. -/
private partial def ctorShapes (adt : Name) (args : Array Expr) : CommandElabM (Array Ctor) := do
  (← dataConstructors adt args).mapM fun (n, tys) => return ⟨n, ← tys.toList.mapM shapeOf⟩
end

/-! ## Impls and their evidence -/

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
    let size ← layoutFor base (field label `LeftSize) a.type
    return #[← evidence base (field label `Left) store a, ← `(Layout.member $(field size `layout)),
      ← evidence base (field label `Right) store b]
  | .sum _ _ f g => return #[← evidence base (field label `Left) store f,
      ← evidence base (field label `Right) store g]
  | s@(.data _ _ _ args ..) => do
    let impl := implOf store s
    (← whereSubjects impl args).mapIdxM fun i (trait, subject) => do
      let arg := field label (.mkSimple s!"Arg{i}")
      if trait == `Sol.Std.std.StorageSize then
        let size ← layoutFor base (field arg `Size) subject
        `(Layout.member $(field size `layout))
      else
        let some t := storageArg? subject | throwError "expected a premise at `storage<a>` in {impl}"
        evidence base arg (trait == `Sol.Std.std.CanStore) (← shapeOf t)

private partial def evidence (base label : Ident) (store : Bool) (s : Shape) : CommandElabM Term := do
  let sig := mkIdent (implOf store s ++ `signature)
  match s with
  | .leaf .. => `(implEvidence $sig [] [])
  | .pair _ _ a b | .sum _ _ a b => `(implEvidence $sig [$(a.ty), $(b.ty)] [$(← children base label store s),*])
  | .data _ _ _ args .. => `(implEvidence $sig [$(← args.mapM loadedSyntax),*] [$(← children base label store s),*])
end

/-! ## Values

A value of a node is built from its share of the sum choices (`"inl"`/`"inr"`) and of the leaf
words, in the order a load or a write meets them: a pair's first component, then its second; a
`sum`'s choice, then its payload; a data type's representation. -/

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
  let f := field name (.mkSimple c.name)
  if fs.isEmpty then `($f) else `($f $(fs.toArray)*)

/-- The value of a node, taking its sum choices and leaf words from the state. A leaf's word is
`Value.word`'s, `uintValue`'s, `addressValue`'s or `Value.bool`'s; a data type's value is its
constructor's, from its fields' values. -/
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

/-- The data type's value `N.C f…` at a representation's sum choices and leaf words, with the
constructor and the choices left for its fields. -/
private def ctorValue (name : Ident) (ctors : Array Ctor) (path : List String) (words : List Term) :
    CommandElabM (Ctor × List String × Term) := do
  let some (c, rest) := ctorOf ctors 0 path | throwError "no constructor at the choices {path}"
  let fs ← (c.fields.mapM fieldValue).run' (rest, words)
  return (c, rest, ← constructorTerm name c fs)

/-! ## Loads -/

private def offset (slot : Term) (n : Nat) : CommandElabM Term :=
  if n == 0 then `(Word.add $slot Word.zero)
  else `(Word.add $slot (Word.ofNatModulo $(Syntax.mkNumLit (toString n))))

/-- What a load returns: a tag test per sum, and at each outcome the value and the address
checks on its path. As in the body, a tag word other than 0 reads the `inr` payload. -/
private inductive Tree where
  | leaf (value : Term) (guards : Array Term)
  | branch (cond : Term) (yes no : Tree)

/-- A load's cases, keeping each outcome's sum choices and leaf words, which `next` turns into a
leaf. A `bool`'s word is `tobool`'s test; an address's is checked clean; a data type's are its
representation's. -/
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

/-- The load of a node at `slot`, in the state `h`: `loadPaths`, each outcome valued by
`fieldValue` from its choices and words. -/
private def loadTree (h : Ident) (s : Shape) (slot : Term) : CommandElabM Tree :=
  loadPaths h s slot #[] #[] #[] fun path words guards => do
    return .leaf (← (fieldValue s).run' (path.toList, words.toList)) guards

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

/-! ## Writes -/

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

/-- One write law's case: the law's name suffix, the leaf variables as binders, the
representation's value (`rep`), the value written (`value`: the data type's, when the node is one's
representation, else `rep`) and the state after the slot writes, in order, from `h.evm`. -/
private structure WriteCase where
  suffix : Name
  binders : Array (TSyntax ``Parser.Term.bracketedBinder)
  rep : Term
  value : Term
  state : Term

/-- The write cases of `s` at slot `k`. With `data := some (label, ctors)`, `s` is that data
type's representation: each case is valued as its constructor and named by the constructor and the
choices left for its fields (`law_C`, `law_C_inl`, …); else by its sum choices (`law_inl`,
`law_inr_inl`, …). A single case is `law`. -/
private def writeCases (s : Shape) (k h : Ident) (data : Option (Ident × Array Ctor)) :
    CommandElabM (Array WriteCase) := do
  let alts ← (alternatives s k).run' 0
  alts.mapM fun alt => do
    let (choices, value) ← match data with
      | none => pure (alt.path, alt.value)
      | some (label, ctors) => do
        let (c, rest, v) ← ctorValue label ctors alt.path (alt.vars.toList.map (⟨·.raw⟩))
        pure (c.name :: rest, v)
    let suffix := if alts.size == 1 then `law else Name.mkSimple ("law_" ++ "_".intercalate choices)
    let binders ← (alt.vars.zip alt.types).mapM fun (x, t) => `(bracketedBinder| ($x : $t))
    let state ← alt.writes.foldlM (fun st (slot, w) => `(Evm.sstore $slot $w $st)) (← `(($h).evm))
    return ({ suffix, binders, rep := alt.value, value, state } : WriteCase)

/-! ## Laws -/

/-- How a law calls its prepared label: a method's body (`invokeBody`) or a function
(`applyFunction`). -/
private inductive Call where
  | method | function

/-- `@[solcore_law] theorem T.suffix {p : Program} (ext : Program.Extends base p) binders… (h : Heap) :
CallOutcome (T called on args) h result state := by tac`, the form of every generated law. -/
private def mkLaw (base target : Ident) (suffix : Name) (call : Call)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (h : Ident) (args : Array Term)
    (result state : Term) (tac : TSyntax `tactic) : CommandElabM Unit := do
  let applied ← match call with
    | .method => `(invokeBody p ($(field target `body) p) $(field target `evidence) [$args,*])
    | .function => `(applyFunction p $(field target `instantiation) $(field target `evidence) [$args,*])
  elabCommand (← `(@[solcore_law] theorem $(field target suffix) {p : Program} (ext : Program.Extends $base p)
      $binders* ($h : Heap) : CallOutcome $applied $h $result $state := by $tac:tactic))

/-- The law of a load (`target`, called on `arg`) of the node `s` at slot `k`: one case per tag
test and address check. The proof splits on each condition the tree meets and runs the body with
`simps`, the conditions and, when an address is checked, the guards' definitions; with
`unfoldRef` it first unfolds `storageRef`. -/
private def mkLoadLaw (base target : Ident) (call : Call) (arg : Term) (s : Shape) (k h : Ident)
    (simps : Array Term) (unfoldRef : Bool) : CommandElabM Unit := do
  let tree ← loadTree h s k
  let conds := tree.conditions.foldl (fun acc c => if acc.any (·.raw.structEq c.raw) then acc else acc.push c) #[]
  let names := (List.range conds.size).toArray.map fun i => mkIdent (Name.mkSimple s!"c{i}")
  let guards : Array Term ← if tree.guarded then pure #[← `(guardedResult), ← `(guardedState), ← `(AddressClean)]
    else pure #[]
  let terms : Array Term := simps ++ guards ++ names.map (⟨·.raw⟩)
  let lemmas ← terms.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
  let mut tac ← `(tactic| solcore_run $target:ident [$lemmas,*])
  for (c, n) in (conds.zip names).reverse do
    tac ← `(tactic| (by_cases $n:ident : $c <;> $tac))
  if unfoldRef then tac ← `(tactic| (simp only [storageRef]; $tac:tactic))
  mkLaw base target `law call #[← `(bracketedBinder| ($k : Word))] h #[arg] (← tree.result) (← tree.state h) tac

/-! ## `solcore_storage_generic` -/

/-- Prepare and prove a composite node after its children; `done` holds the types this
command has prepared. A data type's laws are its own command's. -/
private partial def prepareNode (base label : Ident) (s : Shape) (done : Array Expr) :
    CommandElabM (Array Expr) := do
  let (a, b) ← match s with
    | .pair _ _ a b | .sum _ _ a b => pure (a, b)
    | .leaf .. | .data .. => return done
  let done ← prepareNode base (field label `Left) a done
  let done ← prepareNode base (field label `Right) b done
  if done.contains s.type then return done
  let T := s.ty
  let types ← `([$(a.ty), $(b.ty)])
  let storeImpl := implOf true s
  let writeImpl := implOf false s
  let storeKids ← children base label true s
  let writeKids ← children base label false s
  let writeEv ← `(implEvidence $(mkIdent (writeImpl ++ `signature)) $types [$writeKids,*])
  let load := field label `Load
  let write := field label `Write
  let store := field label `Store
  elabCommand (← `(solcore_storage_rep at $T as $(field label `Rep) in $base))
  elabCommand (← `(solcore_prepare $(mkIdent (storeImpl ++ `load ++ `definition)):ident as $load in $base
    at $types with evidenceDictionary [$storeKids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (writeImpl ++ `write ++ `definition)):ident as $write in $base
    at $types with evidenceDictionary [$writeKids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (storeImpl ++ `store ++ `definition)):ident as $store in $base
    at $types with evidenceDictionary [$(storeKids.push writeEv),*]))
  let k := mkIdent `k
  let h := mkIdent `h
  let ref ← `(storageRef Sol.Std.std.storage.id $T $k)
  mkLoadLaw base load .method ref s k h #[← `(storage_constructed)] false
  -- The write and the store: one law per choice of sum alternatives.
  let kb ← `(bracketedBinder| ($k : Word))
  for w in ← writeCases s k h none do
    for target in #[write, store] do
      mkLaw base target w.suffix .method (#[kb] ++ w.binders) h #[ref, w.value] (← `(.ok .unit)) w.state
        (← `(tactic| solcore_run $target:ident [storage_constructed]))
  return done.push s.type

/-- Prepare `CanStore` and `CanWrite` at a type built from `()`, `word`, `uint256`, `address`,
`bool`, pairs, `sum` and data types whose laws `solcore_storage_derived` gave. Each pair and sum in
it, children first under `N.Left` and `N.Right`, gets `N.Load.law`, and `N.Write.law` and
`N.Store.law` (`law_inl`, `law_inr_inl`, … per choice of sum alternatives). -/
syntax "solcore_storage_generic " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_generic at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let s ← shapeOf (← liftTermElabM (loadedType ty))
    if s matches .leaf .. then throwErrorAt ty "a leaf's storage laws are std's own"
    if s matches .data .. then throwErrorAt ty "a data type's storage laws are `solcore_storage_derived`'s"
    discard <| prepareNode base name s #[]

/-! ## `solcore_storage_derived` -/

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
  | `(solcore_storage_type| ($t:term)) => loadedType t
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

/-- The program of the loaded library that owns the declaration `id`: the innermost one whose
namespace is a prefix of it. -/
private def ownerProgram (ty : Syntax) (id : Name) : CommandElabM Ident := do
  let libs := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf id)
  let some lib := libs.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
    | throwErrorAt ty "no loaded library owns {id}"
  return mkIdent lib.program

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
      | none => ownerProgram ty id
    let some (_, _, rep) ← derivedStorage? e | throwErrorAt ty "{x} has no derived storage impls"
    let s ← shapeOf rep
    let rows ← dataConstructors x args
    let ctors ← ctorShapes x args
    let T ← loadedSyntax e
    let k := mkIdent `k
    let h := mkIdent `h
    -- The constructors' values, at the instantiation the evaluator builds.
    let substitution ← (params.zip args).mapM fun (p, a) => do `(($(← loadedSyntax p), $(← loadedSyntax a)))
    for ((c, tys), i) in rows.zipIdx do
      let fs := (List.range tys.size).toArray.map fun j => mkIdent (Name.mkSimple s!"f{j}")
      let index := Syntax.mkNumLit (toString i)
      let value ← `(Value.constructed
        ⟨⟨$(mkCIdent id), $index⟩, [$substitution,*], [$(← tys.mapM loadedSyntax),*], $T⟩ [$fs,*])
      let type ← fs.foldrM (fun _ acc => `(Value → $acc)) (← `(Value))
      let body ← if fs.isEmpty then pure value else `(fun $fs* => $value)
      elabCommand (← `(solcore_data $(field name (.mkSimple c)) : $type := $body))
    if s matches .pair .. | .sum .. then discard <| prepareNode base (field name `Rep) s #[]
    discard <| layoutFor base (field name `Size) e
    let impl (t : Name) (m : Name) := mkIdent (x ++ t ++ m ++ `definition)
    -- At type arguments, each impl takes its premises' evidence, as a data type that holds it does.
    let self : Shape := .data e T x args name ctors s
    let storeKids ← children base name true self
    let writeKids ← children base name false self
    let canWrite ← evidence base name false self
    let types : Option Term ← if args.isEmpty then pure none else some <$> `([$(← args.mapM loadedSyntax),*])
    let dict (kids : Array Term) : CommandElabM (Option Term) := do
      if args.isEmpty then return none
      return some (← `(evidenceDictionary [$kids,*]))
    let to := field name `To
    let «from» := field name `From
    let load := field name `Load
    let write := field name `Write
    let store := field name `Store
    let assign := field name `Assign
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
    let kb ← `(bracketedBinder| ($k : Word))
    let ok ← `(.ok .unit)
    let evm ← `(($h).evm)
    for w in ← writeCases s k h (some (name, ctors)) do
      mkLaw base to w.suffix .method w.binders h #[w.rep] (← `(.ok $(w.value))) evm
        (← `(tactic| solcore_run $to:ident))
      mkLaw base «from» w.suffix .method w.binders h #[w.value] (← `(.ok $(w.rep))) evm
        (← `(tactic| solcore_run $«from»:ident))
      -- The reference is at `X` and the body passes `storage<rep>` on: unfold `storageRef` and
      -- fold the representation's reference, which `solcore_storage_generic`'s nodes need not do.
      mkLaw base write w.suffix .method (#[kb] ++ w.binders) h #[ref, w.value] ok w.state
        (← `(tactic| (simp only [storageRef]; solcore_run $write:ident [storage_constructed $(s.ty)])))
      for target in #[store, assign] do
        mkLaw base target w.suffix .method (#[kb] ++ w.binders) h #[ref, w.value] ok w.state
          (← `(tactic| solcore_run $target:ident))
    -- The load: one case per tag test and address check, each giving a constructor's value.
    mkLoadLaw base load .method ref self k h #[← `(storage_constructed $(s.ty))] true
    rememberDerived e ((← getCurrNamespace) ++ name.getId)

/-! ## `StorageType` and `solcore_storage_generic_fns`

`StorageType` takes a raw slot word and has impls at `()`, `word`, `uint256`, `bytes32`, `address`,
pairs and `sum`, with the layout of `CanStore`. -/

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
    let size ← layoutFor base (field label `LeftSize) a.type
    return #[← typeEvidenceOf base (field label `Left) a, ← `(Layout.member $(field size `layout)),
      ← typeEvidenceOf base (field label `Right) b]
  | .sum _ _ f g => return #[← typeEvidenceOf base (field label `Left) f, ← typeEvidenceOf base (field label `Right) g]
  | _ => return #[]

/-- The `StorageType` evidence of a node. -/
private partial def typeEvidenceOf (base label : Ident) (s : Shape) : CommandElabM Term := do
  let some impl := typeImplOf? s | throwError "no StorageType impl at{indentExpr s.type}"
  let sig := mkIdent (impl ++ `signature)
  match s with
  | .pair _ _ a b | .sum _ _ a b => `(implEvidence $sig [$(a.ty), $(b.ty)] [$(← typeChildren base label s),*])
  | _ => `(implEvidence $sig [] [])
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
  let done ← prepareTypeNode base (field label `Left) a done
  let done ← prepareTypeNode base (field label `Right) b done
  if done.contains s.type then return done
  let some impl := typeImplOf? s | throwError "no StorageType impl at{indentExpr s.type}"
  let types ← `([$(a.ty), $(b.ty)])
  let kids ← typeChildren base label s
  let load := field label `TypeLoad
  let store := field label `TypeStore
  elabCommand (← `(solcore_prepare $(mkIdent (impl ++ `load ++ `definition)):ident as $load in $base
    at $types with evidenceDictionary [$kids,*]))
  elabCommand (← `(solcore_prepare $(mkIdent (impl ++ `store ++ `definition)):ident as $store in $base
    at $types with evidenceDictionary [$kids,*]))
  let k := mkIdent `k
  let h := mkIdent `h
  mkLoadLaw base load .method (← `(.word $k)) s k h #[] false
  let kb ← `(bracketedBinder| ($k : Word))
  for w in ← writeCases s k h none do
    mkLaw base store w.suffix .method (#[kb] ++ w.binders) h #[← `(.word $k), w.value] (← `(.ok .unit)) w.state
      (← `(tactic| solcore_run $store:ident))
  return done.push s.type

/-- `StorageType` at a type built from `()`, `word`, `uint256`, `address`, pairs and `sum`: each
pair and sum node, children first under `N.Left` and `N.Right`, gets `N.TypeLoad.law`, and
`N.TypeStore.law` per choice of sum alternatives. -/
syntax "solcore_storage_type_laws " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_type_laws at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let s ← shapeOf (← liftTermElabM (loadedType ty))
    if s matches .leaf .. then throwErrorAt ty "a leaf's StorageType laws are std's own"
    discard <| prepareTypeNode base name s #[]

/-- `storeGeneric` and `loadGeneric` at a data type `X` with derived storage laws
(`solcore_storage_derived`, run first), in `X`'s own values: `StorageType` at its `Generic`
representation as `solcore_storage_type_laws` gives it (under `N.Rep`), then
`N.StoreGeneric.law` per constructor and choice, and `N.LoadGeneric.law`. -/
syntax "solcore_storage_generic_fns " solcore_storage_type " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_storage_generic_fns $ty as $name $[in $base]?) => do
    let e ← liftTermElabM (storageType ty)
    let some (adt, args, rep) ← derivedStorage? e | throwErrorAt ty "{e} has no derived storage impls"
    let some label ← derivedLabel? e |
      throwErrorAt ty "no derived storage laws for{indentExpr e}\nrun `solcore_storage_derived` for it first"
    let base ← match base with
      | some b => pure b
      | none => ownerProgram ty adt
    let s ← shapeOf rep
    let ctors ← ctorShapes adt args
    let labelId := mkIdent label
    discard <| prepareTypeNode base (field name `Rep) s #[]
    let repEv ← typeEvidenceOf base (field name `Rep) s
    let T ← loadedSyntax e
    let R := s.ty
    let genericEv ← `(implEvidence $(mkIdent (adt ++ `«impl#Generic» ++ `signature)) [$(← args.mapM loadedSyntax),*] [])
    let storeG := field name `StoreGeneric
    let loadG := field name `LoadGeneric
    elabCommand (← `(solcore_prepare Sol.Std.StorageGeneric.storeGeneric.definition as $storeG in $base
      at [$T, $R] with evidenceDictionary [$genericEv, $repEv]))
    elabCommand (← `(solcore_prepare Sol.Std.StorageGeneric.loadGeneric.definition as $loadG in $base
      at [$T, $R] with evidenceDictionary [$genericEv, $repEv]))
    let k := mkIdent `k
    let h := mkIdent `h
    let kb ← `(bracketedBinder| ($k : Word))
    for w in ← writeCases s k h (some (labelId, ctors)) do
      mkLaw base storeG w.suffix .function (#[kb] ++ w.binders) h #[← `(.word $k), w.value] (← `(.ok .unit)) w.state
        (← `(tactic| solcore_run $storeG:ident))
    mkLoadLaw base loadG .function (← `(.word $k)) (.data e T adt args labelId ctors s) k h #[] false

solcore_law_command "solcore_storage_generic" for Sol.Std
  "StorageGeneric.impl#CanStore<storage(($0,$1)),($0,$1)>.load",
  "StorageGeneric.impl#CanStore<storage(($0,$1)),($0,$1)>.store",
  "StorageGeneric.impl#CanStore<storage(sum($0,$1)),sum($0,$1)>.load",
  "StorageGeneric.impl#CanStore<storage(sum($0,$1)),sum($0,$1)>.store",
  "StorageGeneric.impl#CanWrite<storage(($0,$1)),($0,$1)>.write",
  "StorageGeneric.impl#CanWrite<storage(sum($0,$1)),sum($0,$1)>.write"
solcore_law_command "solcore_storage_type_laws" for Sol.Std
  "StorageGeneric.impl#StorageType<($0,$1)>.load", "StorageGeneric.impl#StorageType<($0,$1)>.store",
  "StorageGeneric.impl#StorageType<sum($0,$1)>.load", "StorageGeneric.impl#StorageType<sum($0,$1)>.store"
solcore_law_command "solcore_storage_generic_fns" for Sol.Std
  "StorageGeneric.loadGeneric", "StorageGeneric.storeGeneric"

end Solcore.Prove.StdLaws
