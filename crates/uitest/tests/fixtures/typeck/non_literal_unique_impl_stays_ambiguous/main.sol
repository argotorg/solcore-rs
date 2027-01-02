pragma solcore;

import * from std;

// Only integer literals take the type of a unique impl: the solver does not
// pick the main type of a goal from the impls.
trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}

function pick<a>() returns (a) {
    return pick();
}

contract C {
    function main() returns (word) {
        return Tag.tag(pick());
    }
}
