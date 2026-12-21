import StdProofs.Instances

/-! std's `mapping` at the two key and value shapes the contracts use: `address` to `uint256`
(`AddressUintMap`) and `address` to a mapping of those (`NestedAddressUintMap`). `solcore_mapping`
(`Instances`) proves each one's index and lookup laws at the hashed slot `mapSlot`
(`MappingHash`). -/

namespace Solcore.Prove.StdLaws

solcore_mapping addressTy uintTy using RepAddress.member RepAddress.encode as AddressUintMap
solcore_mapping addressTy mappingTy(uintTy) using RepAddress.member RepAddress.encode as NestedAddressUintMap

end Solcore.Prove.StdLaws
