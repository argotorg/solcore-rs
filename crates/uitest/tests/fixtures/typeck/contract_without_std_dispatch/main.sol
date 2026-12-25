pragma solcore;

import * from std;

// A contract's generated dispatch comes from std.dispatch. A name the source
// writes is still reported where it is written.
contract Counter {
    count: uint256;

    function get() public returns (uint256) {
        return count;
    }

    function bump(by: Amount) public {
        count = count + by;
    }
}
