import StdProofs
import Sol.Main

/-! `solcore_apart` refuses a contract whose fields take `2^256` slots or more, past which no word
lies: here `uint256`'s size is registered as `2^256 + 1`, which is `1` as a word. -/

namespace Oversized
open Solcore Solcore.Prove StdLaws

solcore_size_leaf Sol.Std.std.«impl#StorageSize<uint256>» : 115792089237316195423570985008687907853269984665640564039457584007913129639937 as WideUint

/-- error: solcore_apart: the contract's fields take -/
#guard_msgs (substring := true) in
solcore_apart Sol.Main.vault.Vault.contract as Apart

end Oversized
