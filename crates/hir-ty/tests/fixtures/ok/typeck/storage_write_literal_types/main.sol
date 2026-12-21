pragma solcore;

import * from std;
import * from std.unsigned;
import * from std.signed;

contract C {
    w: word;
    u: uint256;
    n: uint8;
    s: int8;
    function set() {
        w = 8;
        u = 8;
        n = 8;
        s = 8;
    }
    function main() returns (word) {
        return 0;
    }
}
