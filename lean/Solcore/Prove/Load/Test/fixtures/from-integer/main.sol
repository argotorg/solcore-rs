pragma solcore;

import * from std;

enum Even {
    Even(word)
}

impl Int<Even> {
    function fromInteger(comptime x: integer) returns (Even) {
        return Even(wordFromInteger(integerMul(x, wordToInteger(2))));
    }
}

function convWord(comptime x: integer) returns (word) {
    return Int.fromInteger(x);
}

function convU256(comptime x: integer) returns (uint256) {
    return Int.fromInteger(x);
}

function convEven(comptime x: integer) returns (Even) {
    return Int.fromInteger(x);
}

function convAny<t>(comptime x: integer) returns (t) where t: Int {
    return Int.fromInteger(x);
}

function anyWord(comptime x: integer) returns (word) {
    return convAny(x);
}

function anyU256(comptime x: integer) returns (uint256) {
    return convAny(x);
}

function anyEven(comptime x: integer) returns (Even) {
    return convAny(x);
}
