pragma solcore;
import * from std;
import * from std.dispatch;
enum F {}
impl SigString<F> {
    function sigStr(p: Proxy<F>) returns (string) {
        return "f";
    }
}
function tupleFields<t>(x: TupleValue<t>) returns (t) {
    match (x) {
        case TupleValue(v) {
            return v;
        }
    }
}
// #[scenario("handmarked")]
// #[deploy(0x) -> success]
// #[raw(0xd436297800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "custom-framed") -> success(0x0000000000000000000000000000000000000000000000000000000000000010)]
// #[raw(0x13d1aa2e00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "custom-miss") -> success(0x)]
contract C {
    function f(x: (uint256, uint256)) returns (uint256) {
        match (x) {
            case (a, b) {
                return a + b;
            }
        }
    }
    function callF(x: TupleValue<(uint256, uint256)>) returns (uint256) {
        return f(tupleFields(x));
    }
    function main() {
        assembly {
            mstore(64, memoryguard(128))
        }
        let m = Method(@F, @NonPayable, @TupleValue<(uint256, uint256)>, @uint256, callF);
        RunDispatch.go(m);
    }
}
