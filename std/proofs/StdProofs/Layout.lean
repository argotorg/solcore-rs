import StdProofs.Instances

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

private def existing (base : Name) (ty : Expr) : CommandElabM (Option Ident) := do
  if let some hit := (layouts.getState (← getEnv)).find? (fun e =>
      (e.base == base || e.base == ``Sol.Std.program) && e.type == ty) then return some (mkIdent hit.package)
  liftTermElabM do
    for pkg in #[`Solcore.Prove.StdLaws.SizeUnit, `Solcore.Prove.StdLaws.SizeWord,
        `Solcore.Prove.StdLaws.SizeUint, `Solcore.Prove.StdLaws.SizeAddress] do
      if ← isDefEq ty (mkApp (mkConst ``Layout.type) (mkConst (pkg ++ `layout))) then return some (mkIdent pkg)
    return none

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- Compose concrete size dictionaries for standard leaves, mappings, pairs and sums.
A user-supplied leaf is checked at its loaded method with the same command. -/
syntax "solcore_size_leaf " ident " : " num " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_size_leaf $impl : $slots:num as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    sizeInstance name impl base (← `([])) (← `([])) slots false
    let ty ← liftTermElabM do
      let pkg := (← getCurrNamespace) ++ name.getId ++ `layout
      Tactic.loadedTerm (mkApp (mkConst ``Layout.type) (mkConst pkg))
    discard <| remember base name ty

/-- A data type `X` with the compiler's derived `StorageSize` (`X.impl#StorageSize`), and its
`Generic` representation, the head argument of `X.impl#Generic`. -/
def derivedStorage? (ty : Expr) : CommandElabM (Option (Name × Expr)) := do
  let_expr TypeSystem.Ty.constructor id := ty | return none
  let_expr TypeSystem.TypeConstructorId.declaration decl := id | return none
  let some (.str adt "id") := decl.constName? | return none
  let generic := adt ++ `«impl#Generic» ++ `signature
  unless (← getEnv).contains (adt ++ `«impl#StorageSize» ++ `signature) && (← getEnv).contains generic do
    return none
  liftTermElabM do
    let args ← Term.elabTermAndSynthesize (← `(($(mkCIdent generic)).head.arguments)) none
    let some #[rep] ← getListLit? (← Tactic.loadedTerm (← instantiateMVars args)) | return none
    return some (adt, rep)

/-- A data type's size is its representation's, prepared with fuel for the representation's own
depth, so the recursion is `partial`. -/
private partial def prepareLayout (base label : Ident) : Nat → Expr → CommandElabM Ident
  | 0, _ => throwErrorAt label "layout exceeds the source type depth"
  | fuel+1, ty => do
    if let some known ← existing base.getId ty then return known
    if let some (adt, rep) ← derivedStorage? ty then
      let inner ← prepareLayout base (mkIdent (label.getId ++ `Rep)) (rep.approxDepth.toNat + 1) rep
      sizeInstance label (mkIdent (adt ++ `«impl#StorageSize»)) base (← `([])) (← `([]))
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
      let k ← termOf a
      let v ← termOf b
      elabCommand (← `(solcore_size_mapping $k $v as $label in $base))
      return ← remember base label ty
    composite a b false

/-- Obtain a package, preparing only the sublayouts missing from this program's prefix. A data
type with derived storage impls takes its size through its derived `StorageSize`. -/
def layoutFor (base label : Ident) (ty : Expr) : CommandElabM Ident := do
  let ty ← liftTermElabM (Tactic.loadedTerm ty)
  prepareLayout base label (ty.approxDepth.toNat + 1) ty

-- A tag word and the larger of a zero-slot and a one-slot payload.
solcore_size_sum SizeUnit SizeWord as UnitOrWord

end Solcore.Prove.StdLaws
