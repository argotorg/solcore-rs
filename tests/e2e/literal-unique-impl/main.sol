pragma solcore;

import * from std;
import * from std.dispatch;

// `uint256: Tag` has no impl, so the literal takes the type of the only impl.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}

contract C {
    // #[() -> 42]
    function run() public returns (word) {
        return Tag.tag(42);
    }
}
