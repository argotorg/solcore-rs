import StdProofsTest.Main

/-! The ERC20's one-row chain: approve's selector misses it and reverts in the default
fallback (moved from solcore-lean's `Project/Test/Original.lean`; unchanged). -/

namespace Solcore.Prove.StdProofsTest.Original
open SourceSemantics Dynamic Eval StdLaws.Entry

solcore_prepare_entry Sol.Main.minierc20.MiniERC20.contract as ERC20

/-- All tails following approve's selector miss the original one-method chain. -/
theorem approve_reverts {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State)
    (tail : Evm.Bytes) (cd : s.call.calldata = [0x09, 0x5e, 0xa7, 0xb3] ++ tail)
    (fits : s.call.calldata.length < Core.wordModulus) (zero : Evm.callvalue s = Core.Word.zero) :
    Halts (invokeBody p (ERC20.Runtime.body p) [] []) s (.halted (.revert [0x49, 0x24, 0xae, 0xf0]))
      (StdLaws.selectorState (Core.Word.ofNatModulo 0x4924aef0) (enter s)) := by
  apply ERC20.default_zero ext s fits _ zero
  right
  intro r member
  simp [ERC20.rows] at member
  subst r
  rw [cd]
  change ([0x09, 0x5e, 0xa7, 0xb3] : Evm.Bytes) ≠ ERC20.Methods.run.wire
  decide +kernel

end Solcore.Prove.StdProofsTest.Original
