pragma solcore;

import * from std;
import { uint8 } from std.unsigned;
import { int8 } from std.signed;
import { Generic } from std.Generic;

function qualified(w: word) returns (uint8) {
    return uint8.uint8(w);
}
function short(w: word) returns (int8) {
    return .int8(w);
}
function reference() returns (function (word) returns (uint8)) {
    return uint8.uint8;
}
function unpack(x: uint8) returns (word) {
    match (x) {
        case uint8(w) {
            return w;
        }
    }
}
function field(x: int8) returns (word) {
    return x.value;
}
function assign(x: uint8, w: word) returns (uint8) {
    x.value = w;
    return x;
}
function generic(w: word) returns (uint8) {
    return Generic.to(w);
}
function assemblyWrite(x: uint8, w: word) returns (uint8) {
    assembly {
        x := w
    }
    return x;
}

contract StorageField {
    stored: uint8;
    function main() public returns (word) {
        stored.value = 256;
        return 0;
    }
}
