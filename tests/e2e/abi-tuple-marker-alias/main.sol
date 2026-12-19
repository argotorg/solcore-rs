pragma solcore;
import * from std;
import * from std.dispatch hiding { TupleValue };
import { TupleValue as StdTuple } from std.dispatch;

type TupleValue(t) = StdTuple<t>;

// #[deploy(0x) -> success]
// #[raw(0xd436297800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "f((uint256,uint256))") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
// #[raw(0x13d1aa2e00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "f(uint256,uint256)") -> revert(0x4924aef0)]
contract Pair {
    function f(x: (uint256, uint256)) public returns (uint256) {
        match (x) {
            case (first, _) {
                return first;
            }
        }
    }
}
