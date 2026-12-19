pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;

// Only the marker from std.ABIGeneric enables the codecs for Row.
trait ABIDeriving<t> {}

enum Row {
    Row(uint256)
}

contract C {
    function get() public returns (Row) {
        return Row(7);
    }
}
