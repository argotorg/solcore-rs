import Sol.Main

theorem mint_definition_lookup :
    Sol.Main.own.functions[solcore_position% Sol.Main.main.MiniERC20.mint.definition]? =
      some Sol.Main.main.MiniERC20.mint.definition := rfl

theorem mint_signature :
    Sol.Main.main.MiniERC20.mint.signature.parameters =
      [⟨"amount", .nominal Sol.Std.std.uint256.id [], false⟩] ∧
    Sol.Main.main.MiniERC20.mint.signature.returnTypes = [.unit] := ⟨rfl, rfl⟩

theorem main_extends_std : Sol.Std.program.Extends Sol.Main.program := Sol.Main.extends

theorem mint_body_admitted :
    @Solcore.Prove.Determinism.definitionOK .withFaults Sol.Main.main.MiniERC20.mint.definition.body := by
  have functions := (Bool.and_eq_true_iff.mp Sol.Main.faultCatalog.bodies).1
  exact List.all_eq_true.mp functions _ (Solcore.SourceSemantics.Program.definition_mem_extend
    (List.mem_of_getElem? mint_definition_lookup))
