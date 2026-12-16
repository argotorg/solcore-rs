pragma solcore;
import * from std;
import * from std.dispatch;

type Pair = (uint256, bool);
contract Input { function take(x: Pair) public {} }
