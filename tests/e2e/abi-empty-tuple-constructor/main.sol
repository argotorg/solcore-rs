pragma solcore;
import * from std;
import * from std.dispatch;

// The empty tuple contributes zero bytes to the constructor suffix.
// #[deploy(0x0000000000000000000000000000000000000000000000000000000000000007) -> success]
// #[raw(0x6d4ce63c, label = "get()") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract C {
    n: uint256;
    constructor(p: (uint256, ()), u: ()) {
        match (p) {
            case (x, v) {
                n = x;
            }
        }
    }
    function get() public returns (uint256) {
        return n;
    }
}
