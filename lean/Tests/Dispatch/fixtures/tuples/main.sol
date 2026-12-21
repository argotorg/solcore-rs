pragma solcore;
import {uint256, calldata, array} from std;
import * from std.dispatch;

contract LazyResult { function values(x: calldata<array<bool>>) public returns (calldata<array<bool>>) { return x; } }

enum bytes4 { Local(word) }
contract Lookalike { function take(x: bytes4) public {} }

contract Duplicate {
    function f(a: uint256) public {}
    function f(b: uint256) public {}
}
contract Collision {
    function collision_8764(x: uint256) public {}
    function collision_99992(x: uint256) public {}
}
