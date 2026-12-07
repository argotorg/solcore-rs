import Solcore.Prove.Load.Test.Publisher
import Solcore.Prove.Tactic

/-! The same proof commands read the two published occurrence tables. -/

namespace Solcore.Prove.Load.Test.Publisher
open Frontend SourceInference SourceSemantics Dynamic Eval Tactic
open Core (Word)

solcore_prepare Lower.lower.Shell.contract["mint"] as ShellMint
solcore_prepare Native.left.same.definition as LeftSame
solcore_prepare Native.right.same.definition as RightSame
solcore_prepare Native.main.«impl#Size<word>».size.definition as Size
solcore_prepare Native.main.literalArms.definition as NativeArms
solcore_prepare Control.main.literalArms.definition as SailArms

example (w : Word) (s : Evm.State) :
    Returns Lower.program (ShellMint.body Lower.program) [] [.word w] s (.word w) s := by
  solcore_run ShellMint

example (w : Word) (s : Evm.State) :
    Returns Native.program (LeftSame.body Native.program) [] [.word w] s (.word w) s := by
  solcore_run LeftSame

example (w : Word) (s : Evm.State) :
    Returns Native.program (RightSame.body Native.program) [] [.word w] s (.word w) s := by
  solcore_run RightSame

example (s : Evm.State) :
    Returns Native.program (Size.body Native.program) [] [.word (Word.ofNatModulo 2)] s
      (.word (Word.ofNatModulo 1)) s := by solcore_run Size

private abbrev onBoth (input output : Nat) (s : Evm.State) :=
  Returns Native.program (NativeArms.body Native.program) [] [.word (Word.ofNatModulo input)] s
      (.word (Word.ofNatModulo output)) s ∧
    Returns Control.program (SailArms.body Control.program) [] [.word (Word.ofNatModulo input)] s
      (.word (Word.ofNatModulo output)) s

example (s : Evm.State) : onBoth 0 11 s := by
  constructor
  · solcore_run NativeArms
  · solcore_run SailArms

example (s : Evm.State) : onBoth 2 17 s := by
  have first : Word.ofNatModulo 2 ≠ Word.zero := by decide
  constructor
  · solcore_run NativeArms [first]
  · solcore_run SailArms [first]

example (s : Evm.State) : onBoth 9 7 s := by
  have first : Word.ofNatModulo 9 ≠ Word.zero := by decide
  have second : Word.ofNatModulo 9 ≠ Word.ofNatModulo 2 := by decide
  constructor
  · solcore_run NativeArms [first, second]
  · solcore_run SailArms [first, second]

end Solcore.Prove.Load.Test.Publisher
