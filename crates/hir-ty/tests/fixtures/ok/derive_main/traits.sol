pragma solcore;

import { Generic } from std.Generic;

export { Generic, CloneLike, Marker };

trait CloneLike<a> {
    function clone(value: a) returns (a);
}

impl CloneLike<word> {
    function clone(value: word) returns (word) {
        return value;
    }
}

trait Marker<a> {}

trait Hidden<a> {}
