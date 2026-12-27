import StdProofs.Layout
import StdProofs.Values

/-! `solcore_apart C as Apart`: the premise that the contract's mapping entries do not collide.

`SlotsApart fields entries` is `EntriesApart` (the Lean library's `Tactic/Apart.lean`) at std's
mapping slot `mapSlot`: the listed `(base, key)` entries lie at or past slot `fields`, and two
different pairs have different slots. It speaks of the listed entries only. It is false in two
ways: two listed entries share a slot (a Keccak collision), or a listed entry's slot falls among
the contract's fields (below `fields`). `solcore_apart C as Apart` defines
`Apart entries := SlotsApart n entries`, with `n` the contract's field slots by `Layout`, which it
refuses at `2^256` or more (no word lies past them, so the premise would be false), and records it
as `C`'s premise, which `solcore_outcomes` takes for the contract's runs. The parameters
of std's `uint256` and `address` are written `uintValue x` and `addressValue x` there. -/

namespace Solcore.Prove.StdLaws
open Tactic
open Core (Word)

/-- std's mapping entries at these `(base, key)` pairs lie at or past slot `fields`, and two
different pairs have different slots. -/
abbrev SlotsApart (fields : Nat) (entries : List (Word × Word)) : Prop :=
  EntriesApart mapSlot fields entries

end Solcore.Prove.StdLaws

namespace Solcore.Prove.Tactic
open Lean Meta Elab Command
open StdLaws SourceSemantics Dynamic Eval

solcore_parameter_form uintTy => uintValue with uint_constructed
solcore_parameter_form addressTy => addressValue with address_constructed

/-- Define a contract's premise `Name entries`, that its mapping entries lie past its fields and
do not collide, and record it for `solcore_outcomes`. -/
syntax "solcore_apart " ident " as " ident : command

elab_rules : command
  | `(solcore_apart $contract:ident as $label:ident) => do
    let (owner, name, types) ← liftTermElabM do
      let name ← realizeGlobalConstNoOverloadWithInfo contract
      let libs := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf name)
      let lib := libs.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
      let some lib := lib | throwErrorAt contract "expected a loaded contract"
      let entries ← Tactic.loadedTerm (mkApp (mkConst ``Load.ContractInfo.fields) (mkConst name))
      let some fields := (← getListLit? entries) | throwErrorAt contract "expected a closed field table"
      let mut types := #[]
      for row in fields do
        let_expr Load.ContractField.mk _ ty _ := row | throwError "invalid contract field"
        types := types.push ty
      return (mkIdent lib.program, name, types)
    let allTypes := types.foldr (fun f rest => mkApp2 (mkConst ``TypeSystem.Ty.product) f rest)
      (mkConst ``TypeSystem.Ty.unit)
    let custom := allTypes.find? fun term => term.constName?.any fun n =>
      n == n.getPrefix ++ `id && !(`Sol.Std).isPrefixOf n && !(`Sol.Prelude).isPrefixOf n
    let base := if custom.isSome then owner else mkIdent ``Sol.Std.program
    let layout ← layoutFor base (mkIdentFrom label (label.getId ++ `Fields)) allTypes
    let n ← liftTermElabM do
      let slots ← Term.elabTerm (← `(($(mkIdent (layout.getId ++ `layout))).slots)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let some n ← (evalNat (← reduce (← instantiateMVars slots))).run |
        throwError "expected a closed slot count"
      unless n < 2 ^ 256 do
        throwError "solcore_apart: the contract's fields take {n} slots; no word lies past them"
      pure (Syntax.mkNumLit (toString n))
    elabCommand (← `(
      /-- The contract's mapping entries at these `(base, key)` pairs lie past its fields' slots,
      and two different pairs have different slots. -/
      abbrev $label (entries : List (Core.Word × Core.Word)) : Prop := StdLaws.SlotsApart $n entries))
    let premise ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo label)
    modifyEnv (apartPremises.addEntry · (name, premise))

end Solcore.Prove.Tactic
