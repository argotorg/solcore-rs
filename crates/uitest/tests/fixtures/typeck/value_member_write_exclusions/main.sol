pragma solcore;
import * from std;
struct P {
    x: word;
}
impl Typedef<P, word> {
    function abs(v: word) returns (P) {
        return P(v);
    }
    function rep(p: P) returns (word) {
        return p.x;
    }
}
function staged() returns (word) {
    let p: comptime<P> = P(1);
    p.x = 1;
    return p.x;
}
function stagedParam(comptime p: P) returns (word) {
    p.x = 1;
    return p.x;
}
function mem(p: memory<P>) {
    p.x = 1;
}
function slot(p: storage<P>) {
    p.x = 1;
}
function arrayMember(a: P[], i: uint256) {
    a[i].x = 1;
}
