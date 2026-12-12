import StdProofs.Layout
import StdProofs.Values

/-! `solcore_field C["f"] as F, fSlot`: the law of a contract field's accessor, which returns the
field's storage reference, and `fSlot`, the field's slot. The slot is the sum of the preceding
fields' sizes, by `Layout`'s `layoutFor` over std's size laws. -/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Command
open StdLaws SourceSemantics Dynamic Eval

/-- Read a loaded field and prove the outcome of its accessor. The offset is the sum
of the preceding field sizes as used by the accessor's actual dictionaries. -/
syntax "solcore_field " ident "[" str "]" " as " ident ", " ident (" using " ident)? : command

elab_rules : command
  | `(solcore_field $contract:ident [$field:str] as $label:ident, $slot:ident $[using $userLayout]?) => do
    let (owner, decl, prior, ty) ← liftTermElabM do
      let name ← realizeGlobalConstNoOverloadWithInfo contract
      let libs := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf name)
      let lib := libs.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
      let some lib := lib | throwErrorAt contract "expected a loaded contract"
      let entries ← Tactic.loadedTerm (mkApp (mkConst ``Load.ContractInfo.fields) (mkConst name))
      let some fields := (← getListLit? entries) | throwErrorAt contract "expected a closed field table"
      let mut prior := #[]
      for row in fields do
        let_expr Load.ContractField.mk n ty ref := row | throwError "invalid contract field"
        if (getStringValue? n) == some field.getString then
          let some id := ref.constName? | throwError "expected a loaded accessor"
          return (mkIdent lib.program, mkCIdent (id.getPrefix ++ `definition), prior, ty)
        prior := prior.push ty
      throwErrorAt field "unknown field {field.getString}"
    let prefixType := prior.foldr (fun f rest => mkApp2 (mkConst ``TypeSystem.Ty.product) f rest)
      (mkConst ``TypeSystem.Ty.unit)
    let layout ← match userLayout with
      | some layout => pure (mkIdent (← liftTermElabM do
          let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom layout (layout.getId ++ `layout))
          pure l.getPrefix))
      | none =>
        let custom := prefixType.find? fun term => term.constName?.any fun n =>
          n == n.getPrefix ++ `id && !(`Sol.Std).isPrefixOf n && !(`Sol.Prelude).isPrefixOf n
        let base := if custom.isSome then owner else mkIdent ``Sol.Std.program
        layoutFor base (mkIdentFrom label (label.getId ++ `Prefix)) prefixType
    let pkg := mkIdent (layout.getId ++ `layout)
    let fieldType ← liftTermElabM <| withOptions (fun o => o.setBool `pp.fullNames true) (PrettyPrinter.delab ty)
    let n ← liftTermElabM do
      let some n ← getNatValue? (← whnf (mkApp (mkConst ``Layout.slots) (mkConst pkg.getId))) |
        throwError "expected a closed slot count"
      pure (Syntax.mkNumLit (toString n))
    elabCommand (← `(def $slot := Core.Word.ofNatModulo $n))
    elabCommand (← `(solcore_prepare $decl as $label in $owner))
    let inst := mkIdentFrom label (label.getId ++ `instantiation)
    let fieldFact := mkIdentFrom label (label.getId ++ `field)
    let position := Syntax.mkNumLit (toString prior.size)
    elabCommand (← `(theorem $fieldFact : (Load.ContractInfo.fields $contract)[$position]? =
        some ⟨$field, $fieldType, Frontend.SourceInference.DeclarationInstantiation.declaration $inst⟩ := rfl))
    let law := mkIdentFrom label (label.getId ++ `law)
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $owner p) (h : Heap) :
        CallOutcome (applyFunction p $inst [] []) h (.ok (storageRef Sol.Std.std.storage.id $fieldType $slot)) h.evm := by
      solcore_run $label:ident))

end Solcore.Prove.Tactic
