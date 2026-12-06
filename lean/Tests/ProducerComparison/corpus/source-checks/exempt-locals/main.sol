pragma solcore;

type U = ();
enum Marker { Here }
type M = Marker;
enum Token<T> { Only }

function seven(u: ()) returns (word) { return 7; }

function corrected() returns (word) {
    let u: ();
    return seven(u);
}
function marker() returns (Marker) { let m: Marker; return m; }
function inferredUnit() returns (()) { let u; return u; }
function inferredMarker() returns (Marker) { let m; return m; }

function later() returns (word) {
    let u: ();
    let before = seven(u);
    u = ();
    return before;
}
function branch(c: bool) returns (word) {
    if (c) { let u: (); return seven(u); }
    return 0;
}
function loop(c: bool) returns (Marker) {
    for (; c;) { let m: Marker; return m; }
    return Marker.Here;
}
function loopInit() returns (word) {
    for (let u: (); true;) { return seven(u); }
    return 0;
}
function loopPost() returns (word) {
    let again: bool = true;
    let result: word = 0;
    for (; again; let u: (), result = seven(u)) { again = false; }
    return result;
}

function aliasUnit() returns (()) { let u: U; return u; }
function aliasMarker() returns (Marker) { let m: M; return m; }

function token<T>() returns (Token<T>) { let x: Token<T>; return x; }
