pragma solcore;
import {uint256, calldata, array} from std;
import * from std.dispatch;

type Pair = (uint256, bool);
contract Input { function take(x: Pair) public {} }
contract Output { function give() public returns ((uint256, bool)) { return (1, true); } }
contract Create { constructor(x: Pair) {} }
contract Empty { function empty(x: ()) public {} }
contract Element { function values(x: calldata<array<Pair>>) public {} }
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
