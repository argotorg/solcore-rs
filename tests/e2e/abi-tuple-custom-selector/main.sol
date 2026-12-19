pragma solcore;
import * from std;
import * from std.dispatch;
enum Hand {}
impl Selector<Hand> {
    function compute(p: Proxy<Hand>) returns (bytes4) {
        return bytes4(0x12345678);
    }
}
// #[scenario("manual")]
// #[deploy(0x) -> success]
// #[raw(0x12345678, label = "custom") -> success(0x000000000000000000000000000000000000000000000000000000000000004d)]
// #[raw(0xabcdef01, label = "miss") -> success(0x)]
contract C {
    function main() {
        if (selector_matches(@Hand)) {
            assembly {
                mstore(0, 77)
                return (0, 32)
            }
        }
    }
}
