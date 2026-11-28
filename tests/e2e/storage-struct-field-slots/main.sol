pragma solcore;

pragma no-generic-instance-for Reversed;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
import { sload, sstore } from std.opcodes;

// A field of a struct stored in a contract field lives at the struct's slot
// plus the storage size of the fields before it. Reading or writing the field
// touches that slot only.
struct Owned {
    owner: address;
    pending: address;
    since: uint256;
}

// Hand-written storage impls keep the fields in reverse order, so `b` comes
// first in storage.
struct Reversed {
    a: uint256;
    b: uint256;
}

impl StorageSize<Reversed> {
    function size(x: Proxy<Reversed>) returns (word) {
        return 2;
    }
}

impl CanStore<storage<Reversed>, Reversed> {
    function store(r: storage<Reversed>, v: Reversed) returns (()) {
        match (v) {
            case Reversed(a, b) {
                sstore(Typedef.rep(r), Typedef.rep(b));
                sstore(Typedef.rep(r) + 1, Typedef.rep(a));
            }
        }
    }
    function load(r: storage<Reversed>) returns (Reversed) {
        let b = uint256(sload(Typedef.rep(r)));
        let a = uint256(sload(Typedef.rep(r) + 1));
        return Reversed(a, b);
    }
}

contract C {
    // Slot 0, so `owned` occupies slots 1 to 3 and `reversed` slots 4 and 5.
    counter: uint256;
    owned: Owned;
    reversed: Reversed;

    function setSince(v: uint256) returns (address) {
        owned.since = v;
        return address(7);
    }

    // #[(5) -> 5]
    function writeSince(v: uint256) public returns (uint256) {
        owned.since = v;
        return uint256(sload(3));
    }

    // #[(9) -> 9]
    function readPending(v: uint256) public returns (uint256) {
        sstore(2, Typedef.rep(v));
        return uint256(Typedef.rep(owned.pending));
    }

    // #[(4) -> 5]
    function bumpSince(v: uint256) public returns (uint256) {
        owned.since = v;
        owned.since += uint256(1);
        return uint256(sload(3));
    }

    // Writing `owner` must not write back the `since` that `setSince` stored
    // while the right-hand side was evaluated.
    // #[() -> 99]
    function writeKeepsOtherFields() public returns (uint256) {
        owned.owner = setSince(uint256(99));
        return owned.since;
    }

    // #[(6) -> 6]
    function writeOwner(v: uint256) public returns (uint256) {
        owned.owner = address(Typedef.rep(v));
        return uint256(sload(1));
    }

    // #[(7) -> 7]
    function writeReversedA(v: uint256) public returns (uint256) {
        reversed.a = v;
        return uint256(sload(5));
    }

    // #[(8) -> 8]
    function readReversedB(v: uint256) public returns (uint256) {
        sstore(4, Typedef.rep(v));
        return reversed.b;
    }
}
