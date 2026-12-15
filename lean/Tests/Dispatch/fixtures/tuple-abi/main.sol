pragma solcore;
import * from std;
import * from std.dispatch;

type Pair = (uint256, bool);
contract Input { function take(x: Pair) public {} }
contract Output { function give() public returns ((uint256, bool)) { return (1, true); } }
contract Create { constructor(x: Pair) {} }
contract Empty { function empty(x: ()) public {} }
contract Element { function values(x: calldata<array<Pair>>) public {} }
