pragma solcore;
import * from std;
import * from std.unchecked.unsigned;
import {uint8} from std.unsigned;

function arithmetic(x: word, y: word) returns (word) {
    x += y;
    x *= y;
    x -= y;
    x /= y;
    x %= y;
    return -x;
}

function bits(x: word, y: word) returns (word) {
    let n: uint8 = Typedef.abs(y);
    x <<= n;
    x >>= n;
    x |= y;
    x ^= y;
    x &= ~y;
    return x;
}

function wrapping(x: word, y: word) returns (word) {
    unchecked {
        x += y;
        x -= y;
        x *= y;
        x /= y;
        x %= y;
    }
    return x;
}

function comparisons(x: word, y: word) returns (bool) {
    return x != y && x < y && x <= y && y >= x && y > x && !(x == y);
}

function touch() returns (bool) {
    assembly { sstore(9, 77) }
    return true;
}

function shortCircuit(x: bool) returns (bool) {
    return x || (x && touch());
}

function panicNow(code: word) {
    panic(code);
}

function checkedByte(x: word, y: word) returns (word) {
    let a: uint8 = Typedef.abs(x);
    let b: uint8 = Typedef.abs(y);
    return Typedef.rep(a + b);
}

function uncheckedByte(x: word, y: word) returns (word) {
    let a: uint8 = Typedef.abs(x);
    let b: uint8 = Typedef.abs(y);
    unchecked { return Typedef.rep(a + b); }
}

function dirtyByte(x: word) returns (word) {
    let a: uint8 = Typedef.abs(x);
    return a.rep();
}

function right(x: bool) returns (bool) {
    return x && touch();
}

function dirtyRepresentations(x: word) returns ((word, word)) {
    let a: address = Typedef.abs(x);
    let b: bytes4 = Typedef.abs(x);
    let ra: word = Typedef.rep(a);
    let rb: word = Typedef.rep(b);
    return (ra, rb);
}
