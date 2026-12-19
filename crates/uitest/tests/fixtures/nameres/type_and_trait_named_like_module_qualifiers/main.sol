pragma solcore;

import other.X;
import * as Reader from other.T;

enum X {
    A(word)
}

trait Reader<a> {
    function f(x: a) returns (word);
}

function make() returns (X) {
    return X.A(1);
}
