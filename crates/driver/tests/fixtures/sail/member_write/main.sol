pragma solcore;
trait Add<a> {
    function add(l: a, r: a) returns (a);
}
impl Add<word> {
    function add(l: word, r: word) returns (word) {
        let z: word;
        assembly {
            z := add(l, r)
        }
        return z;
    }
}
struct Cell {
    value: word;
}
struct Point {
    x: word;
    y: word;
}
struct Box {
    inner: Point;
    flag: word;
}
function single(c: Cell) returns (Cell) {
    c.value = 1;
    return c;
}
function two(p: Point) returns (Point) {
    p.x = 1;
    return p;
}
function nested(a: Box) returns (Box) {
    a.inner.y = 4;
    return a;
}
function compound(p: Point) returns (Point) {
    p.x += 1;
    return p;
}
