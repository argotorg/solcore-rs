pragma solcore;

import * from std;
import * from std.unsigned;

// The only impl makes `300` a `uint8`, which the range check rejects.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<uint8> {
    function tag(x: uint8) returns (word) {
        return 1;
    }
}

contract C {
    function main() returns (word) {
        return Tag.tag(300);
    }
}
