pragma solcore;
import * from std;
import * from std.dispatch;

import * from std.Generic;
import * from std.ABIGeneric;
enum Box { Wrap(uint256) }
type Pair = (uint256, bool);
contract Input {
    total: uint256;
    function take(x: Pair) public {}
    function add(amount: uint256) public returns (uint256) {
        total = Num.add(total, amount);
        return total;
    }
    function reset() { total = uint256(0); }
}
function unwrap(x: Box) returns (uint256) {
    match (x) { case Box.Wrap(v) { return v; } }
}
