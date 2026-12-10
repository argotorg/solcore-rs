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

/-- The data types at an instance whose derived storage laws `solcore_storage_derived` gave, and
the label of those laws, so a data type that holds one finds them. -/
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

private def remember (base name : Ident) (ty : Expr) : CommandElabM Ident := do
  let pkg := (← getCurrNamespace) ++ name.getId
  modifyEnv (layouts.addEntry · ⟨base.getId, ty, pkg⟩)
  return mkIdent pkg

private def existing (base : Name) (ty : Expr) : CommandElabM (Option Ident) := do
  if let some hit := (layouts.getState (← getEnv)).find? (fun e =>
      (e.base == base || e.base == ``Sol.Std.program) && e.type == ty) then return some (mkIdent hit.package)
  liftTermElabM do
    for pkg in #[`Solcore.Prove.StdLaws.SizeUnit, `Solcore.Prove.StdLaws.SizeWord,
        `Solcore.Prove.StdLaws.SizeUint, `Solcore.Prove.StdLaws.SizeAddress, `Solcore.Prove.StdLaws.SizeBool] do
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
      sizeInstance label (mkIdent impl) base (← `([$(← args.mapM termOf),*])) (← `([$children,*]))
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
