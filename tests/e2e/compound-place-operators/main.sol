pragma solcore;

// Every compound assignment operator spelling at every indexed place form:
// each subexpression of the place runs once (the trace), and each element
// starts at 10 and is updated once.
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

contract CompoundPlaceOperators {
    c: uint256;
    xs: array<uint256>;
    m: mapping(uint256 => mapping(uint256 => uint256));
    p: Point;
    xss: array<array<uint256>>;
    mx: mapping(uint256 => array<uint256>);

    constructor() {}

    // A chain of every operator spelling on a contract field and on a field of
    // a struct in storage: 10, 13, 10, 30, 10, 1, 2, 2, 3, 24, 12, ~12.
    // #[() -> (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3)]
    function fieldOperators() public returns (uint256, uint256) {
        c = 10;
        p = Point(10, 2);
        c += 3;
        c -= 3;
        c *= 3;
        c /= 3;
        c %= 3;
        c ^= 3;
        c &= 3;
        c |= 3;
        c <<= 3;
        c >>= 1;
        c ~=;
        p.x += 3;
        p.x -= 3;
        p.x *= 3;
        p.x /= 3;
        p.x %= 3;
        p.x ^= 3;
        p.x &= 3;
        p.x |= 3;
        p.x <<= 3;
        p.x >>= 1;
        p.x ~=;
        return (c, p.x);
    }

    // Every operator spelling, each element once from 10.
    // #[() -> (11111111111, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function storageArrayOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        Array.setLength(xs, uint256(0));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        ArrayPush.push(xs, uint256(10));
        reset();
        xs[at(1, 0)] += 3;
        xs[at(1, 1)] -= 3;
        xs[at(1, 2)] *= 3;
        xs[at(1, 3)] /= 3;
        xs[at(1, 4)] %= 3;
        xs[at(1, 5)] ^= 3;
        xs[at(1, 6)] &= 3;
        xs[at(1, 7)] |= 3;
        xs[at(1, 8)] <<= 3;
        xs[at(1, 9)] >>= 1;
        xs[at(1, 10)] ~=;
        return (trace(), xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6], xs[7], xs[8], xs[9], xs[10]);
    }

    // #[() -> (1212121212121212121212, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function nestedMappingOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        m[2][0] = 10;
        m[2][1] = 10;
        m[2][2] = 10;
        m[2][3] = 10;
        m[2][4] = 10;
        m[2][5] = 10;
        m[2][6] = 10;
        m[2][7] = 10;
        m[2][8] = 10;
        m[2][9] = 10;
        m[2][10] = 10;
        reset();
        m[at(1, 2)][at(2, 0)] += 3;
        m[at(1, 2)][at(2, 1)] -= 3;
        m[at(1, 2)][at(2, 2)] *= 3;
        m[at(1, 2)][at(2, 3)] /= 3;
        m[at(1, 2)][at(2, 4)] %= 3;
        m[at(1, 2)][at(2, 5)] ^= 3;
        m[at(1, 2)][at(2, 6)] &= 3;
        m[at(1, 2)][at(2, 7)] |= 3;
        m[at(1, 2)][at(2, 8)] <<= 3;
        m[at(1, 2)][at(2, 9)] >>= 1;
        m[at(1, 2)][at(2, 10)] ~=;
        return (trace(), m[2][0], m[2][1], m[2][2], m[2][3], m[2][4], m[2][5], m[2][6], m[2][7], m[2][8], m[2][9], m[2][10]);
    }

    // #[() -> (1212121212121212121212, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function nestedStorageArrayOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        Array.setLength(xss, uint256(1));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        ArrayPush.push(xss[0], uint256(10));
        reset();
        xss[at(1, 0)][at(2, 0)] += 3;
        xss[at(1, 0)][at(2, 1)] -= 3;
        xss[at(1, 0)][at(2, 2)] *= 3;
        xss[at(1, 0)][at(2, 3)] /= 3;
        xss[at(1, 0)][at(2, 4)] %= 3;
        xss[at(1, 0)][at(2, 5)] ^= 3;
        xss[at(1, 0)][at(2, 6)] &= 3;
        xss[at(1, 0)][at(2, 7)] |= 3;
        xss[at(1, 0)][at(2, 8)] <<= 3;
        xss[at(1, 0)][at(2, 9)] >>= 1;
        xss[at(1, 0)][at(2, 10)] ~=;
        return (trace(), xss[0][0], xss[0][1], xss[0][2], xss[0][3], xss[0][4], xss[0][5], xss[0][6], xss[0][7], xss[0][8], xss[0][9], xss[0][10]);
    }

    // #[() -> (1212121212121212121212, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function mappingOfArraysOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        ArrayPush.push(mx[2], uint256(10));
        reset();
        mx[at(1, 2)][at(2, 0)] += 3;
        mx[at(1, 2)][at(2, 1)] -= 3;
        mx[at(1, 2)][at(2, 2)] *= 3;
        mx[at(1, 2)][at(2, 3)] /= 3;
        mx[at(1, 2)][at(2, 4)] %= 3;
        mx[at(1, 2)][at(2, 5)] ^= 3;
        mx[at(1, 2)][at(2, 6)] &= 3;
        mx[at(1, 2)][at(2, 7)] |= 3;
        mx[at(1, 2)][at(2, 8)] <<= 3;
        mx[at(1, 2)][at(2, 9)] >>= 1;
        mx[at(1, 2)][at(2, 10)] ~=;
        return (trace(), mx[2][0], mx[2][1], mx[2][2], mx[2][3], mx[2][4], mx[2][5], mx[2][6], mx[2][7], mx[2][8], mx[2][9], mx[2][10]);
    }

    // #[() -> (12891289128912891289128912891289128912891289, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function userStorageIndexOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        setSlot(16, 10);
        setSlot(17, 10);
        setSlot(18, 10);
        setSlot(19, 10);
        setSlot(20, 10);
        setSlot(21, 10);
        setSlot(22, 10);
        setSlot(23, 10);
        setSlot(24, 10);
        setSlot(25, 10);
        setSlot(26, 10);
        reset();
        sameSlots(1, Slots.S)[wordAt(2, 16)] += 3;
        sameSlots(1, Slots.S)[wordAt(2, 17)] -= 3;
        sameSlots(1, Slots.S)[wordAt(2, 18)] *= 3;
        sameSlots(1, Slots.S)[wordAt(2, 19)] /= 3;
        sameSlots(1, Slots.S)[wordAt(2, 20)] %= 3;
        sameSlots(1, Slots.S)[wordAt(2, 21)] ^= 3;
        sameSlots(1, Slots.S)[wordAt(2, 22)] &= 3;
        sameSlots(1, Slots.S)[wordAt(2, 23)] |= 3;
        sameSlots(1, Slots.S)[wordAt(2, 24)] <<= 3;
        sameSlots(1, Slots.S)[wordAt(2, 25)] >>= 1;
        sameSlots(1, Slots.S)[wordAt(2, 26)] ~=;
        return (trace(), slot(16), slot(17), slot(18), slot(19), slot(20), slot(21), slot(22), slot(23), slot(24), slot(25), slot(26));
    }

    // #[() -> (1212121212121212121212, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function memoryArrayOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        let a: uint256[] = new uint256[](11);
        for (let i: uint256 = 0; i < 11; i = i + 1) {
            a[i] = 10;
        }
        reset();
        same(1, a)[at(2, 0)] += 3;
        same(1, a)[at(2, 1)] -= 3;
        same(1, a)[at(2, 2)] *= 3;
        same(1, a)[at(2, 3)] /= 3;
        same(1, a)[at(2, 4)] %= 3;
        same(1, a)[at(2, 5)] ^= 3;
        same(1, a)[at(2, 6)] &= 3;
        same(1, a)[at(2, 7)] |= 3;
        same(1, a)[at(2, 8)] <<= 3;
        same(1, a)[at(2, 9)] >>= 1;
        same(1, a)[at(2, 10)] ~=;
        return (trace(), a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
    }

    // #[() -> (12891289128912891289128912891289128912891289, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function userMemoryIndexOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        let a: uint256[] = new uint256[](11);
        for (let i: uint256 = 0; i < 11; i = i + 1) {
            a[i] = 10;
        }
        reset();
        sameWrap(1, Wrap(a))[at(2, 0)] += 3;
        sameWrap(1, Wrap(a))[at(2, 1)] -= 3;
        sameWrap(1, Wrap(a))[at(2, 2)] *= 3;
        sameWrap(1, Wrap(a))[at(2, 3)] /= 3;
        sameWrap(1, Wrap(a))[at(2, 4)] %= 3;
        sameWrap(1, Wrap(a))[at(2, 5)] ^= 3;
        sameWrap(1, Wrap(a))[at(2, 6)] &= 3;
        sameWrap(1, Wrap(a))[at(2, 7)] |= 3;
        sameWrap(1, Wrap(a))[at(2, 8)] <<= 3;
        sameWrap(1, Wrap(a))[at(2, 9)] >>= 1;
        sameWrap(1, Wrap(a))[at(2, 10)] ~=;
        return (trace(), a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
    }

    // #[() -> (123123123123123123123123123123123, 13, 7, 30, 3, 1, 9, 2, 11, 80, 5, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5)]
    function nestedMemoryArrayOperators() public returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256, uint256) {
        let rows: uint256[][] = new uint256[][](1);
        rows[0] = new uint256[](11);
        for (let i: uint256 = 0; i < 11; i = i + 1) {
            rows[0][i] = 10;
        }
        reset();
        sameRows(1, rows)[at(2, 0)][at(3, 0)] += 3;
        sameRows(1, rows)[at(2, 0)][at(3, 1)] -= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 2)] *= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 3)] /= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 4)] %= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 5)] ^= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 6)] &= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 7)] |= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 8)] <<= 3;
        sameRows(1, rows)[at(2, 0)][at(3, 9)] >>= 1;
        sameRows(1, rows)[at(2, 0)][at(3, 10)] ~=;
        return (trace(), rows[0][0], rows[0][1], rows[0][2], rows[0][3], rows[0][4], rows[0][5], rows[0][6], rows[0][7], rows[0][8], rows[0][9], rows[0][10]);
    }
}
