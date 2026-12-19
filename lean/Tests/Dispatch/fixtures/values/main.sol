pragma solcore;
import * from std;
import * from std.dispatch;

contract Values {
    function text(x: memory<string>) public returns (memory<string>) { return x; }
    function blob(x: memory<bytes>) public returns (memory<bytes>) { return x; }
    function flags(x: calldata<array<bool>>) public {}
    function coins(x: uint256[]) public {}
    function results() public returns (uint256, bool) { return (uint256(1), true); }
}
