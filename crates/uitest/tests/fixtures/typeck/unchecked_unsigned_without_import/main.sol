pragma solcore;
import * from std;
import * from std.unsigned;

function wrap(x: uint8) returns (uint8) {
    unchecked {
        return x + x;
    }
}
