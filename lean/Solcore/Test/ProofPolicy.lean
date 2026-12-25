import Lean
import Solcore.Prove.Tactic.Test.Axioms

/-! The proof policy (`Solcore/Prove/Tactic/Test/Axioms.lean`) refuses each way around it: a
theorem added with the kernel's checking switched off, the placeholder of a missing proof, a
declared assumption, native decisions, and theorems resting on code that may run differently from
its checked definition. It admits two kinds of constant that Lean generates, a `T.ctorIdx` with
its alternative implementation and the `_functional` of a definition by `partial_fixpoint`, and
refuses imitations of them written by hand. This file is outside the protected modules on
purpose; `scripts/check-kernel.mjs` would refuse it. -/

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

/-- Elaborate the commands, then restore the environment: the module stores none of their
declarations. -/
local elab "#without_modifying_env " "{" cmds:command+ "}" : command =>
  withoutModifyingEnv do
    for cmd in cmds do elabCommand cmd

-- A theorem of `False` added while the kernel's checking is off, and one that uses it. Neither
-- stays in the module, which every proof project can import.
#without_modifying_env {
  set_option debug.skipKernelTC true in
  run_cmd liftCoreM <| addDecl (.thmDecl {
    name := `Solcore.Test.ProofPolicy.unchecked, levelParams := [], type := mkConst ``False,
    value := mkConst ``True.intro })
  theorem viaUnchecked : False := unchecked
  #solcore_policy_refuses viaUnchecked
  #solcore_policy_refuses unchecked
}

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

-- Native decisions.
theorem nativeDecision : (7 : Nat) = 7 := by native_decide
#solcore_policy_refuses nativeDecision
theorem nativeDecide : (7 : Nat) = 7 := by decide +native
#solcore_policy_refuses nativeDecide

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

-- What Lean generates: the `ctorIdx` of an inductive type with two or more constructors, with its
-- alternative implementation, and the `_functional` of a block of definitions by
-- `partial_fixpoint`, which has no executable code.
inductive Signal (α : Type) : Nat → Type
  | red : Signal α 0
  | amber (hint : α) : Signal α 1
  | green : Signal α 2
theorem amberIndex : (Signal.amber 5 : Signal Nat 1).ctorIdx = 1 := rfl
#solcore_check_axioms amberIndex

mutual
def descend (n : Nat) : Option Nat := if n = 0 then some 0 else ascend (n - 1)
partial_fixpoint
def ascend (n : Nat) : Option Nat := descend n
partial_fixpoint
end
theorem descendZero : descend 0 = some 0 := by rw [descend]; rfl
#solcore_check_axioms descendZero

run_cmd do
  let env ← getEnv
  unless (Compiler.getImplementedBy? env ``Signal.ctorIdx).isSome &&
      isNoncomputable env ``descend.mutual._functional do
    throwError "these tests need a generated `ctorIdx` with an alternative implementation and \
      a generated `_functional` without executable code"

-- Imitations by hand: a `ctorIdx` whose alternative is written by hand, one whose value differs
-- from the one Lean generates, a generated one given another alternative for its own, and a
-- constant without executable code named `_functional`.
set_option genCtorIdx false in
inductive Coin
  | heads
  | tails
def Coin.ctorIdx._impl (_ : Coin) : Nat := 7
@[implemented_by Coin.ctorIdx._impl] def Coin.ctorIdx (x : Coin) : Nat :=
  Coin.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1)
theorem tailsIndex : Coin.tails.ctorIdx = 1 := rfl
#solcore_policy_refuses tailsIndex

set_option genCtorIdx false in
inductive Lamp
  | off
  | on
unsafe def Lamp.ctorIdx._impl (x : Lamp) : Nat := getObjTagNat x
@[implemented_by Lamp.ctorIdx._impl] def Lamp.ctorIdx (x : Lamp) : Nat :=
  Lamp.casesOn (motive := fun _ => Nat) x (nat_lit 1) (nat_lit 0)
theorem offIndex : Lamp.off.ctorIdx = 1 := rfl
#solcore_policy_refuses offIndex

inductive Bell
  | low
  | high
def ring (_ : Bell) : Nat := 0
attribute [implemented_by ring] Bell.ctorIdx._impl
theorem highIndex : Bell.high.ctorIdx = 1 := rfl
#solcore_policy_refuses highIndex

noncomputable def imitation._functional (n : Nat) : Nat := n
theorem aboutImitation : imitation._functional 0 = 0 := rfl
#solcore_policy_refuses aboutImitation

end Solcore.Test.ProofPolicy
