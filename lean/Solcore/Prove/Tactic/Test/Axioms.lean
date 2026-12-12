import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! `#solcore_check_axioms a b …`: each named declaration depends on no axioms beyond Lean's three
(`propext`, `Classical.choice`, `Quot.sound`). Depending on `sorryAx` or on any further axioms is
an error, where `#print axioms` would only print them. -/

namespace Solcore.Prove.Tactic.Test
open Lean Elab Command

/-- The axioms a test's theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless each declaration depends on no axioms beyond `allowedAxioms`. -/
elab "#solcore_check_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let extra := (← collectAxioms name).filter (· ∉ allowedAxioms)
    unless extra.isEmpty do
      throwErrorAt id m!"{name} depends on {extra.toList}"

end Solcore.Prove.Tactic.Test
