pragma solcore;

import { f } from other.T;
import * as C from other.T;
import * as W from other.T;

enum T {
    A(word)
}

type W = word;

contract C {
    function main() {
        let x: W = C.f(1);
        let y = T.A(W.f(f(x)));
    }
}
