pragma solcore;

import * from std;

// A generic impl names no type for the literal to take: as before, the
// literal's type stays ambiguous.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl<a> Tag<a> {
    function tag(x: a) returns (word) {
        return 5;
    }
}

contract C {
    function main() returns (word) {
        return Tag.tag(42);
    }
}
