pragma solcore;
import * from std;
import * from std.dispatch;

import * from std.Generic;
import * from std.ABIGeneric;
enum Box { Wrap(uint256) }
type Pair = (uint256, bool);
contract Input { function take(x: Pair) public {} }
function unwrap(x: Box) returns (uint256) {
    match (x) { case Box.Wrap(v) { return v; } }
}
