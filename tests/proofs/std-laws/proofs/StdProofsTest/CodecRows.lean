import StdProofsTest.Main

/-! The entry of `codecs.sol`'s contract, whose rows `approve` and `transferFrom` have the codecs
`ABI.lean` and `Selected.lean` check: `(address, uint256) → bool` and
`(address, address, uint256) → bool`. -/

namespace Solcore.Prove.StdProofsTest.CodecRows

solcore_prepare_entry Sol.Main.codecs.Codecs.contract as Codecs

end Solcore.Prove.StdProofsTest.CodecRows
