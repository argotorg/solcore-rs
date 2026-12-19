pragma solcore;

import * from std;
import * from std.dispatch;
import { ABIDeriving as Codecs } from std.ABIGeneric;

enum Row {
    Row(uint256)
}

contract C {
    function get() public returns (Row) {
        return Row(7);
    }
}
