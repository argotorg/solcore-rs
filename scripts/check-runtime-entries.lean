import Main.Runtime

/-! Independent statement comparison in the clean public project. -/
open Lean Meta Elab Command Solcore Solcore.Prove StdLaws

elab "check_runtime " method:ident entry:ident selector:num : command => liftTermElabM do
  let program := mkConst ``Sol.Main.program
  let body := mkApp (mkConst ``MiniERC20.ERC20.Runtime.body) program
  let methodFn := mkConst (← realizeGlobalConstNoOverloadWithInfo method)
  let atMain := mkApp2 methodFn program (mkApp (mkConst ``SourceSemantics.Program.Extends.refl) program)
  let actual ← inferType (mkConst (← realizeGlobalConstNoOverloadWithInfo entry))
  let expected ← forallTelescope (← inferType atMain) fun xs source => do
    let a := source.getAppArgs
    let s := a[4]!
    let initial := mkApp (mkConst ``entryMemory) s
    let some argv ← getListLit? a[3]! | throwErrorAt method "expected flat method arguments"
    let words := Load.listExpr (mkConst ``Core.Word) (argv.map (·.appArg!))
    let sel := mkApp (mkConst ``Core.Word.ofNatModulo) (toExpr selector.getNat)
    let packet := mkApp2 (mkConst ``callBytes) sel words
    let calldata := mkApp (mkConst ``Evm.Call.calldata) (mkApp (mkConst ``Evm.State.call) s)
    let clean := (argv.filter (·.isAppOf ``addressValue)).map (mkApp (mkConst ``cleanAddress) ·.appArg!)
    let guards := #[← mkEq calldata packet, ← mkEq (mkApp (mkConst ``Evm.callvalue) s) (mkConst ``Core.Word.zero)] ++ clean
    let rootArgs := #[program,body,a[2]!,Load.listExpr (mkConst ``SourceSemantics.Dynamic.Value) #[],s]
    let result := a[5]!.replaceFVar s initial
    let conclusion ← if source.isAppOf ``Reverts then pure (mkAppN (mkConst ``EntryRevertsExact) (rootArgs.push result)) else do
      unless source.isAppOf ``Returns do throwErrorAt method "expected Returns or Reverts"
      let post := a[6]!.replaceFVar s initial
      let (bytes,final) ← if result.isConstOf ``SourceSemantics.Dynamic.Value.unit then
          pure (Load.listExpr (mkConst ``UInt8) #[], mkApp (mkConst ``unitEncoded) post)
        else do
          let word ← if result.isAppOf ``SourceSemantics.Dynamic.Value.bool then pure (mkApp (mkConst ``flagWord) result.appArg!)
            else if result.isAppOf ``uintValue then pure result.appArg!
            else throwErrorAt method "unexpected ERC20 output {result}"
          pure (mkApp (mkConst ``Evm.wordBytes) word, mkApp2 (mkConst ``wordEncoded) post word)
      pure (mkAppN (mkConst ``EntryOutputs) (rootArgs ++ #[bytes,final]))
    mkForallFVars xs (← mkArrowN guards conclusion)
  unless ← isDefEq expected actual do throwErrorAt entry "runtime statement differs from the method and ABI"

open MiniERC20
check_runtime approve_returns approve_entry 0x095ea7b3
check_runtime mint_returns mint_entry 0xa0712d68
check_runtime transferFrom_holder transferFrom_holder_entry 0x23b872dd
check_runtime transferFrom_allowed transferFrom_allowed_entry 0x23b872dd
check_runtime transferFrom_insufficient transferFrom_insufficient_entry 0x23b872dd
check_runtime run_returns run_entry 0xc0406226

/-- A handwritten statement also exercises dispatch with the hypotheses already introduced. -/
theorem approve_wire_check (caller spender amount : Core.Word) (s : Evm.State)
    (calledBy : Evm.caller s = caller) (wire : s.call.calldata = callBytes ERC20.Methods.approve.word [spender, amount])
    (zero : Evm.callvalue s = Core.Word.zero) (clean : cleanAddress spender) :
    EntryOutputs Sol.Main.program (ERC20.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes (flagWord true)) (wordEncoded (afterApprove (entryMemory s) caller spender amount) (flagWord true)) := by
  solcore_entry_apply ERC20["approve"] using approve_returns
