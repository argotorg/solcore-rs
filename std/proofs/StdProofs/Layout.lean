import StdProofs.Instances

/-! Find or prepare the `StorageSize` layout of a type, for the storage commands that need one
(`solcore_storage_generic`, `solcore_storage_derived`, `solcore_field`).

`layoutFor base N T` returns the package of `T`'s layout (`P.layout`, a `Layout`): one of std's
leaves (`stdLayouts`), one this program's prefix has already registered at `T`, or a new one it
prepares under `N` from the layouts of `T`'s parts, children first: a pair or a `sum` by
`binarySize`, a mapping by `solcore_size_mapping`, a data type with the compiler's derived
`StorageSize` through its `Generic` representation and its type arguments' sizes. A type it cannot
build so needs `solcore_size_leaf impl : n as N`, which prepares and checks a leaf's size at its
loaded method and registers it.

The helpers that read a loaded impl or data type (`typeSpine`, `substituteParameters`,
`loadedList`, `whereSubjects`, `derivedStorage?`) are shared with `StorageGeneric`'s generator. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command

/-- A checked size and its evidence can be shared by several prefixes in one library. -/
private structure KnownLayout where
  base : Name
  type : Expr
  package : Name

private initialize layouts : SimplePersistentEnvExtension KnownLayout (Array KnownLayout) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[] }

private def remember (base name : Ident) (ty : Expr) : CommandElabM Ident := do
  let pkg := (← getCurrNamespace) ++ name.getId
  modifyEnv (layouts.addEntry · ⟨base.getId, ty, pkg⟩)
  return mkIdent pkg

/-- A registered layout at `ty` for `base` or for std's program, else one of std's leaves. -/
private def existing (base : Name) (ty : Expr) : CommandElabM (Option Ident) := do
  if let some hit := (layouts.getState (← getEnv)).find? (fun e =>
      (e.base == base || e.base == ``Sol.Std.program) && e.type == ty) then return some (mkIdent hit.package)
  liftTermElabM do
    for layout in stdLayouts do
      if ← isDefEq ty (mkApp (mkConst ``Layout.type) (mkConst layout)) then return some (mkIdent layout.getPrefix)
    return none

/-- `solcore_size_leaf impl : n as N`: prepare the size method of the one-type impl `impl` (a leaf
`layoutFor` cannot build), prove that it returns `n` (`N.law`) and register `N.layout` for its
type. -/
syntax "solcore_size_leaf " ident " : " num " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_size_leaf $impl : $slots:num as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    sizeInstance name impl base (← `([])) (← `([])) slots false
    let ty ← liftTermElabM do
      let pkg := (← getCurrNamespace) ++ name.getId ++ `layout
      Tactic.loadedTerm (mkApp (mkConst ``Layout.type) (mkConst pkg))
    discard <| remember base name ty

/-- A type's head and its type arguments. -/
partial def typeSpine : Expr → Expr × Array Expr
  | e => match e.app2? ``TypeSystem.Ty.application with
    | some (f, a) => let (head, args) := typeSpine f; (head, args.push a)
    | none => (e, #[])

/-- Put `args` for an impl's or a data type's type parameters `params`. -/
def substituteParameters (params args : Array Expr) (e : Expr) : Expr :=
  e.replace fun x => do
    let p ← x.app1? ``TypeSystem.Ty.parameter
    let i ← params.findIdx? (· == p)
    args[i]?

/-- A closed list of loaded data, in constructor form. -/
def loadedList (t : Term) : CommandElabM (Array Expr) := liftTermElabM do
  let e ← Term.elabTermAndSynthesize t none
  let some xs ← getListLit? (← Tactic.loadedTerm (← instantiateMVars e))
    | throwError "expected a closed list{indentD t}"
  return xs

/-- The `where` premises of a loaded impl at `args`: each premise's trait and its subject. -/
def whereSubjects (impl : Name) (args : Array Expr) : CommandElabM (Array (Name × Expr)) := do
  let sig := mkCIdent (impl ++ `signature)
  let params ← loadedList (← `(($sig).parameters))
  let preds ← loadedList (← `(($sig).wherePredicates))
  preds.mapM fun pred => do
    let_expr Solcore.Frontend.TraitResolution.Predicate.mk _ _ trait subject _ := pred
      | throwError "expected a premise of {impl}"
    let_expr Solcore.Frontend.ProgramTraitId.declaration d := trait | throwError "expected a declared trait in {impl}"
    let some (.str t "id") := d.constName? | throwError "expected a loaded trait in {impl}"
    return (t, substituteParameters params args subject)

/-- A data type `X`, or `X<a, …>` at type arguments, with the compiler's derived `StorageSize`
(`X.impl#StorageSize`): `X`, the arguments and its `Generic` representation at them, the head
argument of `X.impl#Generic`. -/
def derivedStorage? (ty : Expr) : CommandElabM (Option (Name × Array Expr × Expr)) := do
  let (head, args) := typeSpine ty
  let_expr TypeSystem.Ty.constructor id := head | return none
  let_expr TypeSystem.TypeConstructorId.declaration decl := id | return none
  let some (.str adt "id") := decl.constName? | return none
  let generic := adt ++ `«impl#Generic» ++ `signature
  unless (← getEnv).contains (adt ++ `«impl#StorageSize» ++ `signature) && (← getEnv).contains generic do
    return none
  let params ← loadedList (← `(($(mkCIdent generic)).parameters))
  unless params.size == args.size do return none
  let #[rep] ← loadedList (← `(($(mkCIdent generic)).head.arguments)) | return none
  return some (adt, args, substituteParameters params args rep)

/-- A data type's size is its representation's, prepared with fuel for the representation's own
depth, so the recursion is `partial`. -/
private partial def prepareLayout (base label : Ident) : Nat → Expr → CommandElabM Ident
  | 0, _ => throwErrorAt label "layout exceeds the source type depth"
  | fuel+1, ty => do
    if let some known ← existing base.getId ty then return known
    if let some (adt, args, rep) ← derivedStorage? ty then
      let inner ← prepareLayout base (mkIdent (label.getId ++ `Rep)) (rep.approxDepth.toNat + 1) rep
      -- At type arguments, the derived size takes each argument's size, in its `where` order.
      let impl := adt ++ `«impl#StorageSize»
      let premises ← whereSubjects impl args
      let children ← premises.mapIdxM fun i (_, a) => do
        let pkg ← prepareLayout base (mkIdent (label.getId ++ .mkSimple s!"Arg{i}")) (a.approxDepth.toNat + 1) a
        `(($(mkIdent (pkg.getId ++ `layout))).member)
      sizeInstance label (mkIdent impl) base (← `([$(← args.mapM loadedSyntax),*])) (← `([$children,*]))
        (← `(($(mkIdent (inner.getId ++ `layout))).slots)) false
      return ← remember base label ty
    let composite (a b : Expr) (sum : Bool) : CommandElabM Ident := do
      let left ← prepareLayout base (mkIdent (label.getId ++ `Left)) fuel a
      let right ← prepareLayout base (mkIdent (label.getId ++ `Right)) fuel b
      binarySize left right label base sum
      remember base label ty
    let_expr TypeSystem.Ty.product a b := ty | do
      let_expr TypeSystem.Ty.application f b := ty | throwError "no prepared StorageSize for {ty}; use solcore_size_leaf"
      let_expr TypeSystem.Ty.application g a := f | throwError "no prepared StorageSize for {ty}"
      let_expr TypeSystem.Ty.constructor id := g | throwError "no prepared StorageSize for {ty}"
      let_expr TypeSystem.TypeConstructorId.declaration decl := id | throwError "no prepared StorageSize for {ty}"
      if decl.isConstOf ``Sol.Prelude.sum.id then return ← composite a b true
      unless decl.isConstOf ``Sol.Std.std.mapping.id do throwError "no prepared StorageSize for {ty}"
      let k ← loadedSyntax a
      let v ← loadedSyntax b
      elabCommand (← `(solcore_size_mapping $k $v as $label in $base))
      return ← remember base label ty
    composite a b false

/-- Obtain a package, preparing only the sublayouts missing from this program's prefix. A data
type with derived storage impls takes its size through its derived `StorageSize`. -/
def layoutFor (base label : Ident) (ty : Expr) : CommandElabM Ident := do
  let ty ← liftTermElabM (Tactic.loadedTerm ty)
  prepareLayout base label (ty.approxDepth.toNat + 1) ty

end Solcore.Prove.StdLaws
