pragma solcore;

import * from std;

// `uint256: Tag` has no impl and `word` is the only type with one, so `42`
// is a `word`.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}

contract C {
    function main() returns (word) {
        return Tag.tag(42);
    }
}
