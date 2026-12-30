pragma solcore;

import * from std;
import * from std.dispatch;

// A `require` with a string message: std's law for the message takes a premise on free memory.
contract Guarded {
    total: uint256;

    function add(amount: uint256) public {
        require(amount != 0, "zero amount");
        total = total + amount;
    }
}
