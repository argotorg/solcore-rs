pragma solcore;

import * from std;
import * from std.dispatch;

// A constructor with an argument and a check.
contract Seeded {
    owner: address;
    limit: uint256;

    constructor(initial: uint256) {
        require(initial != 0, "zero limit");
        owner = msgSender();
        limit = initial;
    }

    function limitOf() public returns (uint256) {
        return limit;
    }
}
