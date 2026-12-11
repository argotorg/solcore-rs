pragma solcore;
import * from std;
import * from std.dispatch;

contract DispatchBasicShape {
    function id(x: uint256) public returns (uint256) {
        return x;
    }

    function answer() public returns (uint256) {
        return uint256(42);
    }
}
