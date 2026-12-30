pragma solcore;

import * from std;
import * from std.dispatch;

// Methods that pass a string message: std's law for the message takes a premise on free memory.
contract Guarded {
    total: uint256;

    function add(amount: uint256) public {
        require(amount != 0, "zero amount");
        total = total + amount;
    }

    function addThenTotal(amount: uint256) public returns (uint256) {
        require(amount != 0, "zero amount");
        total = total + amount;
        return total;
    }

    function close() public {
        revertWithError("closed");
    }

    function addChecked(amount: uint256, limit: uint256) public returns (uint256) {
        require(amount != 0, "zero amount");
        require(amount <= limit, "above the limit");
        total = total + amount;
        return total;
    }
}
