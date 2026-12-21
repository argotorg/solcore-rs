pragma solcore;
import * from std;
struct Pair<a, b> {
    first: a;
    second: b;
}
type Row = Pair<word, bool>;

function set<a, b>(p: Pair<a, b>, v: b) returns (Pair<a, b>) {
    p.second = v;
    return p;
}
function branch(p: Row, cond: bool) returns (bool) {
    if (cond) {
        p.second = true;
    }
    return p.second;
}
function memoryIndex(a: word[], i: uint256, v: word) {
    a[i] = v;
}
function mappingIndex(m: storage<mapping(word => word)>, i: word, v: word) {
    m[i] = v;
}
