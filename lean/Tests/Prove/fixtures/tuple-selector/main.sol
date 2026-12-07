pragma solcore;
import * from std;
import * from std.dispatch;
contract Pair {
    // #[((1, 2)) -> 7]
    function f(x: (uint256, uint256)) public returns (uint256) { return uint256(7); }
}
