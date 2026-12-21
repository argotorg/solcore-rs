pragma solcore;

import util;

enum E {
    A,
    B
}

function f() returns (word) {
    return 1;
}

function g() returns (word) {
    return 2;
}

export { f, g, f, E(A, B, A) };
export { E(A), E(B) };
export util.{ h, h };
export util.{ D(X, X) };
