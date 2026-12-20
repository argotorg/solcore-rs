import Solcore.Prove.Tactic.Prepare.Command

/-!
# Prepared bodies

`solcore_prepare` (`Prepare/Command.lean`) prepares a loaded body at closed type arguments:
`Prepare/Registry.lean` records its rules, `Prepare/Emit.lean` adds its data and facts over
every extension of the base program, `Prepare/Forms.lean` gives each form's facts, and
`Helpers.lean` reads the loaded data.
-/
