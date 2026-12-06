pragma solcore;

import * from std;

function free(a: word, a: word) returns (word) {
    return a;
}

trait T<A> {
    function m(a: A, a: A);
}

impl T<word> {
    function m(p: word, p: word) {}
}

contract C {
    constructor(c: word, c: word) {}
    function main() {}
    function method(v: word, v: word) {}
}

function closure() {
    let f = lam (x: word, x: word) -> word {
        return x;
    };
}

function yulLists() {
    assembly {
        function params(a, a) {}
        function results() -> b, b {}
        function both(c) -> c {}
        function pair() -> p, q {}
        let d, d := pair()
        let e
        e, e := pair()
        function unders(_, _) {}
    }
}
