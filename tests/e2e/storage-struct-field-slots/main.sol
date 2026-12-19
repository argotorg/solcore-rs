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
    function store(r: storage<Reversed>, v: Reversed) returns (()) where storage<Reversed>: CanWrite<Reversed> {
        CanWrite.write(r, v);
    }
    function load(r: storage<Reversed>) returns (Reversed) {
        let b = uint256(sload(Typedef.rep(r)));
        let a = uint256(sload(Typedef.rep(r) + 1));
        return Reversed(a, b);
    }
}

impl CanWrite<storage<Reversed>, Reversed> {
    function write(r: storage<Reversed>, v: Reversed) returns (()) {
        match (v) {
            case Reversed(a, b) {
                sstore(Typedef.rep(r), Typedef.rep(b));
                sstore(Typedef.rep(r) + 1, Typedef.rep(a));
            }
        }
    }
}

// Fields of more than one slot come before the fields that are read and
// written: `inner` and `pair` take two slots each, and `status` three, one for
// each of its two tags and one for the value of `Done`.
struct Inner {
    a: uint256;
    b: uint256;
}

enum Status {
    Idle,
    Active,
    Done(uint256)
}

struct Wide {
    inner: Inner;
    pair: (uint256, uint256);
    status: Status;
    name: memory<string>;
    last: uint256;
}

contract C {
    // Slot 0, so `owned` occupies slots 1 to 3 and `reversed` slots 4 and 5.
    // `wide` occupies slots 6 to 14: `inner` 6 and 7, `pair` 8 and 9, `status`
    // 10 to 12, `name` 13 and `last` 14.
    counter: uint256;
    owned: Owned;
    reversed: Reversed;
    wide: Wide;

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

    function setReversedB(v: uint256) returns (uint256) {
        reversed.b = v;
        return 5;
    }

    // With hand-written storage impls the whole struct is stored, and it is
    // loaded after the right-hand side is evaluated, so the `b` that
    // `setReversedB` stored is kept as well.
    // #[() -> (5, 99)]
    function writeReversedKeepsOtherFields() public returns (uint256, uint256) {
        reversed = Reversed(10, 20);
        reversed.a = setReversedB(99);
        return (reversed.a, reversed.b);
    }

    // The same holds for a compound assignment.
    // #[() -> (15, 99)]
    function bumpReversedKeepsOtherFields() public returns (uint256, uint256) {
        reversed = Reversed(10, 20);
        reversed.a += setReversedB(99);
        return (reversed.a, reversed.b);
    }

    function second(p: (uint256, uint256)) returns (uint256) {
        match (p) {
            case (_, b) {
                return b;
            }
        }
    }

    function doneValue(s: Status) returns (uint256) {
        match (s) {
            case Status.Idle {
                return 0;
            }
            case Status.Active {
                return 1;
            }
            case Status.Done(v) {
                return v;
            }
        }
    }

    // #[(5) -> 5]
    function writeWideLast(v: uint256) public returns (uint256) {
        wide.last = v;
        return uint256(sload(14));
    }

    // #[(9) -> 9]
    function readWideLast(v: uint256) public returns (uint256) {
        sstore(14, Typedef.rep(v));
        return wide.last;
    }

    // #[(4) -> 4]
    function writeWideStatus(v: uint256) public returns (uint256) {
        wide.status = Status.Done(v);
        return uint256(sload(12));
    }

    // #[(6) -> 6]
    function readWidePair(v: uint256) public returns (uint256) {
        sstore(9, Typedef.rep(v));
        return second(wide.pair);
    }

    // A read of a field finds what a store of the whole struct wrote.
    // #[(7) -> (2, 4, 5, 7)]
    function readsAfterWholeStore(v: uint256) public returns (uint256, uint256, uint256, uint256) {
        wide = Wide(Inner(1, 2), (3, 4), Status.Done(5), "wide", v);
        return (wide.inner.b, second(wide.pair), doneValue(wide.status), wide.last);
    }

    // A load of the whole struct finds what the writes of the fields stored,
    // and each write leaves the fields next to it as they were.
    // #[(7) -> (2, 40, 50, 7)]
    function wholeLoadAfterWrites(v: uint256) public returns (uint256, uint256, uint256, uint256) {
        wide = Wide(Inner(1, 2), (3, 4), Status.Idle, "wide", 6);
        wide.pair = (30, 40);
        wide.status = Status.Done(50);
        wide.last = v;
        match (wide) {
            case Wide(inner, pair, status, _, last) {
                return (inner.b, second(pair), doneValue(status), last);
            }
        }
    }
}
