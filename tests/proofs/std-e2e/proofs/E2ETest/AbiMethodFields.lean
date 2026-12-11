import StdProofs
import Sol.Main

/-! `tests/e2e/abi-method-fields`, the module `abi_method_fields` of `Sol.Main` (its contract `C`):
the methods that return their argument, any value of its type, `o`, which returns `One(())`
through the derived `Generic.from` and `Generic.to`, and `envelope`, which returns `.Hit(One(()))`. `a` and
`descriptors` are not loaded: their bodies use impls the compiler derives (`ABIAttribs` of `Row` and
its decoder in `a`, `MethodFields` of `One` in `descriptors`), and the loader leaves out a body with
evidence of a derived impl. -/
namespace Solcore.Prove.E2ETest.AbiMethodFields
open StdLaws SourceSemantics Dynamic Eval

solcore_prepare Sol.Main.abi_method_fields.C.contract["r"] as R
solcore_prepare Sol.Main.abi_method_fields.C.contract["g"] as G
solcore_prepare Sol.Main.abi_method_fields.C.contract["e"] as E
solcore_prepare Sol.Main.abi_method_fields.C.contract["f"] as F
solcore_prepare Sol.Main.abi_method_fields.C.contract["boxed"] as Boxed
solcore_prepare Sol.Main.abi_method_fields.C.contract["outer"] as Outer
solcore_prepare Sol.Main.abi_method_fields.C.contract["o"] as O
solcore_prepare Sol.Main.abi_method_fields.C.contract["envelope"] as Envelope
solcore_prepare Sol.Main.abi_method_fields.One.«impl#Generic».from.definition as OneFrom
solcore_prepare Sol.Main.abi_method_fields.One.«impl#Generic».to.definition as OneTo

/-- `One(())`. -/
noncomputable abbrev oneValue : Value :=
  .constructed ⟨⟨Sol.Main.abi_method_fields.One.id, 0⟩, [], [.constructor (.builtin .unit)],
    TypeSystem.Ty.nominal Sol.Main.abi_method_fields.One.id []⟩ [.unit]

/-- `Envelope.Hit(One(()))`. -/
noncomputable abbrev envelopeValue : Value :=
  .constructed ⟨⟨Sol.Main.abi_method_fields.Envelope.id, 0⟩, [],
    [TypeSystem.Ty.nominal Sol.Main.abi_method_fields.One.id []],
    TypeSystem.Ty.nominal Sol.Main.abi_method_fields.Envelope.id []⟩ [oneValue]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem r_returns (v : Value) (s : Evm.State) : Returns p (R.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run R

theorem g_returns (v : Value) (s : Evm.State) : Returns p (G.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run G

theorem e_returns (v : Value) (s : Evm.State) : Returns p (E.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run E

theorem f_returns (v : Value) (s : Evm.State) : Returns p (F.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run F

theorem boxed_returns (v : Value) (s : Evm.State) : Returns p (Boxed.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Boxed

theorem outer_returns (v : Value) (s : Evm.State) : Returns p (Outer.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Outer

theorem o_returns (s : Evm.State) : Returns p (O.body p) [] [oneValue] s oneValue s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run O [OneFrom, OneTo]

theorem envelope_returns (s : Evm.State) : Returns p (Envelope.body p) [] [] s envelopeValue s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Envelope

end
end Solcore.Prove.E2ETest.AbiMethodFields
