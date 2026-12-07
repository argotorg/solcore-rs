import Solcore.Prove.Std.Laws.Instances

namespace Solcore.Prove.StdLaws

solcore_mapping addressTy uintTy using RepAddress.member RepAddress.encode as AddressUintMap
solcore_mapping addressTy mappingTy(uintTy) using RepAddress.member RepAddress.encode as NestedAddressUintMap

end Solcore.Prove.StdLaws
