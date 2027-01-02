pragma solcore;

import * from std;

trait Tag<a> {
    function tag(x: a) returns (word);
}

impl Tag<word> {
    function tag(x: word) returns (word) {
        return x;
    }
}

function f() returns (word) {
    return Tag.tag(42);
}
