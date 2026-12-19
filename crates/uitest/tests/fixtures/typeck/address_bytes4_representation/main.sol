pragma solcore;

import * from std;

function rawAddress(w: word) returns (address) {
    return address.address(w);
}

function rawBytes4() returns (function (word) returns (bytes4)) {
    return bytes4.bytes4;
}

function addressPattern(x: address) returns (word) {
    match (x) {
        case address(w) {
            return w;
        }
    }
}

function bytes4Pattern(x: bytes4) returns (word) {
    match (x) {
        case bytes4(w) {
            return w;
        }
    }
}
