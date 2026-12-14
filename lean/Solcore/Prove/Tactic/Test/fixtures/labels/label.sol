pragma solcore;

import * from std;

enum uint256 { uint256(word) }

impl Int<uint256> {
    function fromInteger(comptime x: integer) returns (uint256) {
        let w: comptime<word> = checked(x, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639935);
        return uint256(w);
    }
}

enum Tenths { Tenths(word) }

impl Int<Tenths> {
    function fromInteger(comptime x: integer) returns (Tenths) {
        let w: comptime<word> = checked(integerMul(x, 10), 0, 10000);
        return Tenths(w);
    }
}

impl Same<Tenths> {
    function same(x: Tenths, y: Tenths) returns (bool) {
        match (x, y) {
            case (Tenths(a), Tenths(b)) { return nonzero(eqWord(divWord(a, 10), divWord(b, 10))); }
        }
    }
}

function divWord(x: word, y: word) returns (word) { let r: word; assembly { r := div(x, y) } return r; }

enum Bit { Zero, One }

impl Int<Bit> {
    function fromInteger(comptime x: integer) returns (Bit) {
        let w: comptime<word> = checked(x, 0, 2);
        match (w) {
            case 0 { return Bit.Zero; }
            default { return Bit.One; }
        }
    }
}

enum Name { Name(string) }

impl Int<Name> {
    function fromInteger(comptime x: integer) returns (Name) {
        return Name("label");
    }
}

function onU(x: uint256) returns (word) {
    match (x) {
        case 1 { return 11; }
        default { return 0; }
    }
}

function onI(x: int8) returns (word) {
    match (x) {
        case 127 { return 1; }
        default { return 0; }
    }
}

function onT(x: Tenths) returns (word) {
    match (x) {
        case 1 { return 1; }
        default { return 0; }
    }
}

function onBit(x: Bit) returns (word) {
    match (x) {
        case 0 { return 0; }
        default { return 1; }
    }
}

function onBitTwice(x: Bit) returns (word) {
    match (x) {
        case 1 { return 1; }
        case 2 { return 2; }
        default { return 0; }
    }
}

function onName(x: Name) returns (word) {
    match (x) {
        case 1 { return 1; }
        default { return 0; }
    }
}

function isOne<t>(x: t) returns (word) where t: Int {
    match (x) {
        case 1 { return 1; }
        default { return 0; }
    }
}
