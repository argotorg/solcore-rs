pragma solcore;
import * from std;
import * from std.dispatch;

type Pair = (uint256, bool);
contract Output { function give() public returns ((uint256, bool)) { return (1, true); } }
