pragma solcore;

import * from std;

// `uint256` satisfies the constraint, so `42` stays a `uint256` although
// `word` has an impl too.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}
impl Tag<uint256> {
    function tag(x: uint256) returns (word) {
        return 7;
    }
}

contract C {
    function main() returns (word) {
        return Tag.tag(42);
    }
}
