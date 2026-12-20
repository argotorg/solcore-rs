import Lean
import Solcore.Prove.Tactic.Test.Axioms

/-! The proof policy (`Solcore/Prove/Tactic/Test/Axioms.lean`) refuses each way around it: a
theorem added with the kernel's checking switched off, the placeholder of a missing proof, a
declared assumption, native decisions and reflection, and theorems resting on code that may run
differently from its checked definition. This file is outside the protected modules on purpose;
`scripts/check-kernel.mjs` would refuse it. -/

namespace Solcore.Test.ProofPolicy
open Lean Elab Command

/-- Fail unless `#solcore_check_axioms` refuses the declaration; the refusal's messages are
dropped. -/
elab "#solcore_policy_refuses " id:ident : command => do
  let saved := (← get).messages
  let refused ← try
      elabCommand (← `(command| #solcore_check_axioms $id))
      pure (← get).messages.hasErrors
    catch _ => pure true
  modify fun state => { state with messages := saved }
  unless refused do
    throwErrorAt id "the proof policy accepted {id.getId}"

theorem plain : 2 + 2 = 4 := rfl
#solcore_check_axioms plain

theorem classical (p : Prop) : p ∨ ¬ p := Classical.em p
#solcore_check_axioms classical

-- A theorem of `False` added while the kernel's checking is off, and one that uses it.
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl {
  name := `Solcore.Test.ProofPolicy.unchecked, levelParams := [], type := mkConst ``False,
  value := mkConst ``True.intro })
theorem viaUnchecked : False := unchecked
#solcore_policy_refuses viaUnchecked
#solcore_policy_refuses unchecked

-- The placeholder of a missing proof, with its warning switched off.
set_option warn.sorry false in
run_cmd liftCoreM <| addDecl (.thmDecl {
  name := `Solcore.Test.ProofPolicy.unfinished, levelParams := [], type := mkConst ``False,
  value := mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``Bool.true) })
#solcore_policy_refuses unfinished

-- A declared assumption, added without the keyword.
run_cmd liftCoreM <| addDecl (.axiomDecl {
  name := `Solcore.Test.ProofPolicy.extraPremise, levelParams := [], type := mkConst ``False,
  isUnsafe := false })
theorem presumed : False := extraPremise
#solcore_policy_refuses presumed

-- Native decisions and reflection.
theorem nativeDecision : (7 : Nat) = 7 := by native_decide
#solcore_policy_refuses nativeDecision
theorem nativeDecide : (7 : Nat) = 7 := by decide +native
#solcore_policy_refuses nativeDecide
set_option linter.deprecated false in
theorem reflected (b : Bool) (h : Lean.reduceBool b = true) : b = true := Lean.ofReduceBool b true h
#solcore_policy_refuses reflected

-- Code that may run differently from its checked definition, under a theorem.
opaque sealed : Nat := 0
theorem aboutSealed : sealed = sealed := rfl
#solcore_policy_refuses aboutSealed

def compiledOnly : Bool := false
@[implemented_by compiledOnly] def logical : Bool := true
theorem logicalTrue : logical = true := rfl
#solcore_policy_refuses logicalTrue

@[extern "lean_nat_add"] def delegated (a b : Nat) : Nat := a + b
theorem delegatedAdds : delegated 1 2 = 3 := rfl
#solcore_policy_refuses delegatedAdds

partial def spin (n : Nat) : Nat := spin n
theorem aboutSpin : spin = spin := rfl
#solcore_policy_refuses aboutSpin

noncomputable def chosen : Bool := Classical.choice inferInstance
theorem aboutChosen : chosen = chosen := rfl
#solcore_policy_refuses aboutChosen

unsafe def unchecked' (n : Nat) : Nat := n
#solcore_policy_refuses unchecked'

end Solcore.Test.ProofPolicy
