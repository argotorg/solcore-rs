pragma solcore;
import * from std;
import { uint8 } from std.unsigned;
struct Point {
    x: word;
}
enum Choice {
    Held(word)
}
function missing(p: Point) {
    p.y = 1;
}
function scalar(v: word) {
    v.x = 1;
}
function unnamed(v: Choice) {
    v.x = 1;
}
function wrong(p: Point) {
    p.x = true;
}
function temporary() {
    Point(2).x = 1;
}
function hidden(n: uint8) {
    n.value = 1;
}
function unassigned(flag: bool) returns (word) {
    let p: Point;
    if (flag) {
        p.x = 1;
    }
    return p.x;
}
