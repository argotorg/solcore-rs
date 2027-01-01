pragma solcore;

import * from std;
import * from std.unsigned;

// `word` and `uint8` have a `Tag` impl, but only `word` has an `Other` impl,
// so the literal passed to `both` is a `word`.
trait Tag<a> {
    function tag(x: a) returns (word);
}
trait Other<a> {
    function other(x: a) returns (word);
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
impl Other<word> {
    function other(x: word) returns (word) {
        return x;
    }
}

function both<a>(x: a) returns (word) where a: Tag, a: Other {
    return Tag.tag(x) + Other.other(x);
}

contract C {
    function main() returns (word) {
        return both(42);
    }
}
