import Solcore.Prove.Tactic.Cells

/-! `Runs a s r t`: a run of `a` from the EVM state `s` ends in `r` at `t` at any caller heap. The
entry laws (`Entry.Halts`) and the composition at a selected callback (`ABI/Compose`) state their
runs with it. -/

namespace Solcore.Prove.StdLaws
open SourceSemantics.Dynamic Eval

/-- An outcome at any caller heap with this EVM state. Private cells can be appended. -/
abbrev Runs (a : EvalM Value) (s : Evm.State) (out : Except Stop Value) (t : Evm.State) :=
  ∀ cells : List Cell, CallOutcome a ⟨cells, s⟩ out t

end Solcore.Prove.StdLaws
