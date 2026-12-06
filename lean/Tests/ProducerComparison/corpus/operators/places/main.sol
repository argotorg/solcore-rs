pragma solcore;
import * from std;

function key() returns (word) {
    let k: word;
    assembly {
        k := add(sload(9), 1)
        sstore(9, k)
    }
    return k;
}

function step() returns (word) {
    let table: storage<mapping(word => word)> = Typedef.abs(12);
    table[key()] += 5;
    let first: word = 1;
    return table[first];
}

function storageLength() returns (word) {
    let a: storage<array<word>> = Typedef.abs(23);
    let n: uint256 = a.length;
    return Typedef.rep(n);
}

function nested() returns (word) {
    let t: storage<mapping(word => mapping(word => word))> = Typedef.abs(11);
    let i: word = 3;
    let j: word = 4;
    t[i][j] = 7;
    return t[i][j];
}

function declaredLength() returns (word) {
    let a: storage<array<word>> = Typedef.abs(23);
    let n: uint256 = Length.length(a);
    return Typedef.rep(n);
}

function arraySlot(i: word, value: word) returns (word) {
    let a: storage<array<word>> = Typedef.abs(23);
    a[i] = value;
    return a[i];
}
