import StdProofs.ABIGeneric
import StdProofs.ABI.Decoding
import StdProofs.ABI.Selected

/-! The nodes of `TupleValue<(uint256, uint256)>`, the form a method's one parameter `(uint256,
uint256)` reaches dispatch in through the compiler's adapter: `UintPairAttribs` and
`UintPairDecode` for `(uint256, uint256)`, the `ABITuple` nodes over them, and
`UintPairValueAttribs` and `UintPairValueDecode` for `TupleValue`; and `uintPairValue x y`, the
value `TupleValue((x, y))`. On the wire the tuple is static, so its calldata is two words after the
selector. A row's own codec (`Entry/Codec`) builds the same nodes from the row's dictionary. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word wordModulus)

solcore_abi_attribs_pair UintAttribs UintAttribs as UintPairAttribs
solcore_abi_attribs_tuple UintPairAttribs as UintPairTuple
solcore_abi_attribs_tuple_value UintPairAttribs using UintPairTuple as UintPairValueAttribs
solcore_abi_decode_pair UintDecode UintDecode using UintAttribs as UintPairDecode
solcore_abi_decode_tuple UintPairDecode from UintPairAttribs as UintPairTupleDecode
solcore_abi_tuple_value_decode UintPairAttribs UintPairDecode as UintPairValueDecode
solcore_data UintPairValueDecode.member : TraitEvidence :=
  implEvidence Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».signature
    [UintPairAttribs.type, calldataReaderTy] [readerMember, UintPairAttribs.member, UintPairDecode.member]
/-- Its calldata: two words in place. -/
abbrev UintPairValueDecode.shape := UintPairDecode.shape

/-- The argument value of `TupleValue((x, y))`. -/
noncomputable abbrev uintPairValue (x y : Word) : Value := tupleValue UintPairAttribs.type (.product (uintValue x) (uintValue y))

end Solcore.Prove.StdLaws
