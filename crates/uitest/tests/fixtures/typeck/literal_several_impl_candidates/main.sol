pragma solcore;

import * from std;
import * from std.unsigned;

// Both `word` and `uint8` have an impl and neither is `uint256`: the literal
// keeps the default and the diagnostic lists the types it could have.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}
impl Tag<uint8> {
    function tag(x: uint8) returns (word) {
        return 1;
    }
}

contract C {
    function main() returns (word) {
        return Tag.tag(42);
    }
}
