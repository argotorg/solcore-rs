pragma solcore;
import * from std;
import * from std.dispatch;
enum F {}
impl SigString<F> {
    function sigStr(p: Proxy<F>) returns (string) {
        return "f";
    }
}
type Wrapped = TupleValue<(uint256, uint256)>;
type Descriptor = Method<F, NonPayable, Wrapped, uint256, function (Wrapped) returns (uint256)>;
// The old selector rewrite finds Pair's public method name inside this unrelated type.
enum XDispatchNameTy_Pair_trapX {}
impl Selector<XDispatchNameTy_Pair_trapX> {
    function compute(p: Proxy<XDispatchNameTy_Pair_trapX>) returns (bytes4) {
        return bytes4(0x12345678);
    }
}
// #[scenario("pair")]
// #[deploy(0x) -> success]
// #[raw(0xd436297800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "pair-selector") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
// #[raw(0x07f050bb00000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000026869000000000000000000000000000000000000000000000000000000000000, label = "tuple-echo") -> success(0x00000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000026869000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xddd2d85e, label = "Selector.compute on tuple descriptor") -> success(0xd436297800000000000000000000000000000000000000000000000000000000)]
// #[raw(0x8372d15a, label = "distinct selector instance") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
contract Pair {
    function tupleSelector() public returns (bytes4) {
        return Selector.compute(@Descriptor);
    }
    function trap() public returns (bool) {
        return selector_matches(@XDispatchNameTy_Pair_trapX);
    }

    function f(x: (uint256, uint256)) public returns (uint256) {
        return uint256(7);
    }
    function echo(x: (uint256, memory<string>)) public returns ((uint256, memory<string>)) {
        return x;
    }
}
