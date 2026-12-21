pragma solcore;

// The place of a compound assignment is evaluated once, in source order, at
// every place form: its subexpressions run once, then the old value is read,
// then the right-hand side runs, then the element is written. Each case resets
// the trace and returns it with the written value; `clobber*` sets the place
// to 100 while the right-hand side runs and returns 5, so 15 or 25 shows that
// the old value was read before the right-hand side.
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

// Slot 4096 records calls as decimal digits: each call appends its tag.
function note(tag: word) {
    assembly {
        sstore(4096, add(mul(sload(4096), 10), tag))
    }
}

function reset() {
    assembly {
        sstore(4096, 0)
    }
}

function trace() returns (uint256) {
    let t: word;
    assembly {
        t := sload(4096)
    }
    return Typedef.abs(t);
}

function at(tag: word, i: uint256) returns (uint256) {
    note(tag);
    return i;
}

function wordAt(tag: word, i: word) returns (word) {
    note(tag);
    return i;
}

function value(tag: word, v: uint256) returns (uint256) {
    note(tag);
    return v;
}

function same(tag: word, a: uint256[]) returns (uint256[]) {
    note(tag);
    return a;
}

function sameRows(tag: word, a: uint256[][]) returns (uint256[][]) {
    note(tag);
    return a;
}

// Sets `a[i]` to 100 and returns 5.
function clobberMem(tag: word, a: uint256[], i: uint256) returns (uint256) {
    note(tag);
    a[i] = 100;
    return 5;
}

// A user's collection in storage: its write lookup notes 8 and its read
// lookup notes 9; element `i` is slot 8192 + i.
enum Slots {
    S
}

impl LValueIdxAccess<(Slots, word), storage<word>> {
    function lookup(x: (Slots, word)) returns (storage<word>) {
        note(8);
        match (x) {
            case (_, i) {
                return Typedef.abs(i + 8192);
            }
        }
    }
}

impl RValueIdxAccess<(Slots, word), word> {
    function lookup(x: (Slots, word)) returns (word) {
        note(9);
        match (x) {
            case (_, i) {
                let v: word;
                assembly {
                    v := sload(add(i, 8192))
                }
                return v;
            }
        }
    }
}

function sameSlots(tag: word, s: Slots) returns (Slots) {
    note(tag);
    return s;
}

function slot(i: word) returns (uint256) {
    let v: word;
    assembly {
        v := sload(add(i, 8192))
    }
    return Typedef.abs(v);
}

function setSlot(i: word, v: word) {
    assembly {
        sstore(add(i, 8192), v)
    }
}

function clobberSlot(tag: word, i: word) returns (word) {
    note(tag);
    setSlot(i, 100);
    return 5;
}

// A user's collection over a memory array: its write lookup notes 8 and its
// read lookup notes 9.
enum Wrap {
    Wrap(uint256[])
}

impl LValueIdxAccess<(Wrap, uint256), memref<uint256>> {
    function lookup(xi: (Wrap, uint256)) returns (memref<uint256>) {
        note(8);
        match (xi) {
            case (Wrap(inner), j) {
                return lidx(inner, j);
            }
        }
    }
}

impl RValueIdxAccess<(Wrap, uint256), uint256> {
    function lookup(xi: (Wrap, uint256)) returns (uint256) {
        note(9);
        match (xi) {
            case (Wrap(inner), j) {
                return inner[j];
            }
        }
    }
}

function sameWrap(tag: word, w: Wrap) returns (Wrap) {
    note(tag);
    return w;
}

// A storage array reached through a handle.
function sameHandle(tag: word, h: storage<array<uint256>>) returns (storage<array<uint256>>) {
    note(tag);
    return h;
}

// Sets `h[i]` to 100 and returns 5.
function clobberHandle(tag: word, h: storage<array<uint256>>, i: uint256) returns (uint256) {
    note(tag);
    h[i] = 100;
    return 5;
}

function bumpThrough(h: storage<array<uint256>>, i: uint256) {
    h[at(1, i)] += clobberHandle(2, h, i);
}

// Returns `c[0]` and increments it.
function bump(c: uint256[]) returns (uint256) {
    c[0] += 1;
    return 0;
}

struct Point {
    x: uint256;
    y: uint256;
}

struct Box {
    inner: Point;
    flag: uint256;
}

contract CompoundPlaceOnce {
    c: uint256;
    xs: array<uint256>;
    m: mapping(uint256 => mapping(uint256 => uint256));
    p: Point;
    xss: array<array<uint256>>;
    mx: mapping(uint256 => array<uint256>);

    constructor() {}

    // #[() -> (3, 15)]
    function local() public returns (uint256, uint256) {
        reset();
        let x: uint256 = 10;
        x += value(3, 5);
        return (trace(), x);
    }

    // #[() -> (3, 15)]
    function field() public returns (uint256, uint256) {
        reset();
        c = 10;
        c += clobberC(3);
        return (trace(), c);
    }

    function clobberC(tag: word) returns (uint256) {
        note(tag);
        c = 100;
        return 5;
    }

    // #[() -> (123, 25)]
    function memoryArray() public returns (uint256, uint256) {
        reset();
        let a: uint256[] = [uint256(10), uint256(20)];
        same(1, a)[at(2, 1)] += clobberMem(3, a, 1);
        return (trace(), a[1]);
    }

    // #[() -> (1234, 15)]
    function nestedMemoryArray() public returns (uint256, uint256) {
        reset();
        let rows: uint256[][] = new uint256[][](2);
        rows[0] = [uint256(1), uint256(2)];
        rows[1] = [uint256(10), uint256(4)];
        sameRows(1, rows)[at(2, 1)][at(3, 0)] += clobberMem(4, rows[1], 0);
        return (trace(), rows[1][0]);
    }

    // #[() -> (23, 25)]
    function storageArray() public returns (uint256, uint256) {
        reset();
        xs = [uint256(10), uint256(20)];
        xs[at(2, 1)] += clobberXs(3, 1);
        return (trace(), xs[1]);
    }

    function clobberXs(tag: word, i: uint256) returns (uint256) {
        note(tag);
        xs[i] = 100;
        return 5;
    }

    // #[() -> (123, 25)]
    function storageHandleCall() public returns (uint256, uint256) {
        reset();
        xs = [uint256(10), uint256(20)];
        sameHandle(1, xs)[at(2, 1)] += clobberHandle(3, xs, 1);
        return (trace(), xs[1]);
    }

    // #[() -> (12, 25)]
    function storageHandleParameter() public returns (uint256, uint256) {
        reset();
        xs = [uint256(10), uint256(20)];
        bumpThrough(xs, 1);
        return (trace(), xs[1]);
    }

    // #[() -> (123, 15)]
    function nestedMapping() public returns (uint256, uint256) {
        reset();
        m[1][2] = 10;
        m[at(1, 1)][at(2, 2)] += clobberM(3);
        return (trace(), m[1][2]);
    }

    function clobberM(tag: word) returns (uint256) {
        note(tag);
        m[1][2] = 100;
        return 5;
    }

    // #[() -> (123, 15)]
    function nestedStorageArray() public returns (uint256, uint256) {
        reset();
        Array.setLength(xss, uint256(2));
        ArrayPush.push(xss[1], uint256(3));
        ArrayPush.push(xss[1], uint256(10));
        xss[at(1, 1)][at(2, 1)] += clobberXss(3);
        return (trace(), xss[1][1]);
    }

    function clobberXss(tag: word) returns (uint256) {
        note(tag);
        xss[1][1] = 100;
        return 5;
    }

    // #[() -> (123, 15)]
    function mappingOfArrays() public returns (uint256, uint256) {
        reset();
        ArrayPush.push(mx[1], uint256(1));
        ArrayPush.push(mx[1], uint256(10));
        mx[at(1, 1)][at(2, 1)] += clobberMx(3);
        return (trace(), mx[1][1]);
    }

    function clobberMx(tag: word) returns (uint256) {
        note(tag);
        mx[1][1] = 100;
        return 5;
    }

    // #[() -> (12893, 15)]
    function userStorageIndex() public returns (uint256, uint256) {
        setSlot(1, 10);
        reset();
        sameSlots(1, Slots.S)[wordAt(2, 1)] += clobberSlot(3, 1);
        return (trace(), slot(1));
    }

    // #[() -> (12893, 25)]
    function userMemoryIndex() public returns (uint256, uint256) {
        reset();
        let a: uint256[] = [uint256(10), uint256(20)];
        sameWrap(1, Wrap(a))[at(2, 1)] += clobberMem(3, a, 1);
        return (trace(), a[1]);
    }

    // #[() -> (3, 15)]
    function valueStructField() public returns (uint256, uint256) {
        reset();
        let q: Box = Box(Point(10, 2), 3);
        q.inner.x += value(3, 5);
        return (trace(), q.inner.x);
    }

    // #[() -> (3, 15)]
    function storageStructField() public returns (uint256, uint256) {
        reset();
        p = Point(10, 2);
        p.x += clobberP(3);
        return (trace(), p.x);
    }

    function clobberP(tag: word) returns (uint256) {
        note(tag);
        p = Point(100, 2);
        return 5;
    }

    // The finding: `next` runs once, so `c[0]` is 1 and `m[0]` is 5.
    // #[() -> 105]
    function memoryIssue() public returns (uint256) {
        let c: uint256[] = new uint256[](1);
        let m: uint256[] = new uint256[](1);
        m[bump(c)] += 5;
        return c[0] * 100 + m[0];
    }

    // A plain assignment evaluates its place before the right-hand side too.
    // #[() -> (12, 5)]
    function plainMemoryArray() public returns (uint256, uint256) {
        let a: uint256[] = [uint256(10), uint256(20)];
        reset();
        a[at(1, 1)] = value(2, 5);
        return (trace(), a[1]);
    }

    // #[() -> (12, 5)]
    function plainStorageArray() public returns (uint256, uint256) {
        xs = [uint256(10), uint256(20)];
        reset();
        xs[at(1, 1)] = value(2, 5);
        return (trace(), xs[1]);
    }

    // #[() -> (123, 5)]
    function plainNestedMapping() public returns (uint256, uint256) {
        reset();
        m[at(1, 3)][at(2, 4)] = value(3, 5);
        return (trace(), m[3][4]);
    }

    // #[() -> (123, 5)]
    function plainNestedStorageArray() public returns (uint256, uint256) {
        Array.setLength(xss, uint256(1));
        ArrayPush.push(xss[0], uint256(10));
        reset();
        xss[at(1, 0)][at(2, 0)] = value(3, 5);
        return (trace(), xss[0][0]);
    }

    // #[() -> (1283, 5)]
    function plainUserStorageIndex() public returns (uint256, uint256) {
        reset();
        sameSlots(1, Slots.S)[wordAt(2, 40)] = 5 + Typedef.rep(value(3, 0));
        return (trace(), slot(40));
    }

    // #[() -> (1283, 5)]
    function plainUserMemoryIndex() public returns (uint256, uint256) {
        let a: uint256[] = [uint256(10), uint256(20)];
        reset();
        sameWrap(1, Wrap(a))[at(2, 1)] = value(3, 5);
        return (trace(), a[1]);
    }

    // #[() -> (1234, 5)]
    function plainNestedMemoryArray() public returns (uint256, uint256) {
        let rows: uint256[][] = new uint256[][](1);
        rows[0] = [uint256(10)];
        reset();
        sameRows(1, rows)[at(2, 0)][at(3, 0)] = value(4, 5);
        return (trace(), rows[0][0]);
    }
}
