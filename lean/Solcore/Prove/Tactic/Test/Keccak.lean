import Solcore.Prove.Tactic.Keccak

/-! The Keccak evaluator on known digests: the empty input, three bytes, and inputs one byte short
of a block of 136 bytes, of a whole block and one byte over it, where the padding takes its three
shapes. Then the EVM's hash of closed bytes through the evaluator. -/
namespace Solcore.Prove.Tactic.Test.Keccak
open Tactic
open Core (Word)

example : Keccak.hashBytes [] =
    Word.ofNatModulo 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by
  decide +kernel

example : Keccak.hashBytes [0x61, 0x62, 0x63] =
    Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 := by
  decide +kernel

example : Keccak.hashBytes (List.replicate 135 0x61) =
    Word.ofNatModulo 0x34367dc248bbd832f4e3e69dfaac2f92638bd0bbd18f2912ba4ef454919cf446 := by
  decide +kernel

example : Keccak.hashBytes (List.replicate 136 0x61) =
    Word.ofNatModulo 0xa6c4d403279fe3e0af03729caada8374b5ca54d8065329a3ebcaeb4b60aa386e := by
  decide +kernel

example : Keccak.hashBytes (List.replicate 137 0x61) =
    Word.ofNatModulo 0xd869f639c7046b4929fc92a4d988a8b22c55fbadb802c0c66ebcd484f1915f39 := by
  decide +kernel

-- A closed hash of the EVM, rewritten to the evaluator before the kernel decides it.
example : Evm.hashBytes ("deposit(uint256)").toUTF8.data.toList =
    Word.ofNatModulo 0xb6b55f256c3eb337f96418d59e773db6e805074f5e574a2bebb7d71394043619 := by
  rw [Keccak.hashBytes_eq]
  decide +kernel

-- The same from the evaluator's value.
example : Evm.hashBytes [0x61, 0x62, 0x63] =
    Word.ofNatModulo 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 :=
  Keccak.hashBytes_of (by decide +kernel)

end Solcore.Prove.Tactic.Test.Keccak
