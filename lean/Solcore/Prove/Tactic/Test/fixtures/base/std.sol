pragma solcore;

// The tactic tests' own std: each item exists because a test in Tactic/Test needs its path.
// The five string functions are the compiler's intrinsics, which it admits only here.
export {string, memory(*), concatLit, strlenLit, keccakLit, keccakWordLit, revertLit, int8(*), Same, Put, slot(*),
    box(*), eqWord, ltWord, addWord, sload_, sstore_, flip, nonzero, both, differ, putAt, clear,
    checked, fail, check, relay, unbox, first};

enum string {}
enum memory<t> { memory(word) }
enum int8 { int8(word) }
enum slot { slot(word) }
enum box<a> { box(a) }

function concatLit(comptime a: string, comptime b: string) returns (string) { return ""; }
function strlenLit(comptime a: string) returns (word) { return 0; }
function keccakLit(comptime a: string) returns (word) { return 0; }
function keccakWordLit(comptime a: word) returns (word) { return 0; }
function revertLit(comptime s: string) returns (()) { return; }

function eqWord(x: word, y: word) returns (word) { let r: word; assembly { r := eq(x, y) } return r; }
function ltWord(x: word, y: word) returns (word) { let r: word; assembly { r := lt(x, y) } return r; }
function addWord(x: word, y: word) returns (word) { let r: word; assembly { r := add(x, y) } return r; }
function sload_(k: word) returns (word) { let r: word; assembly { r := sload(k) } return r; }
function sstore_(k: word, v: word) returns (()) { assembly { sstore(k, v) } }

function flip(b: bool) returns (bool) {
    match (b) {
        case false { return true; }
        case true { return false; }
    }
}

function nonzero(x: word) returns (bool) {
    match (x) {
        case 0 { return false; }
        default { return true; }
    }
}

function both(x: bool, y: bool) returns (bool) {
    match (x, y) {
        case (true, y) { return y; }
        case (false, _) { return false; }
    }
}

trait Same<a> { function same(x: a, y: a) returns (bool); }

impl Same<word> {
    function same(x: word, y: word) returns (bool) { return nonzero(eqWord(x, y)); }
}

impl<a> Same<box<a>> where a: Same {
    function same(x: box<a>, y: box<a>) returns (bool) { return true; }
}

function differ<a>(x: a, y: a) returns (bool) where a: Same { return flip(Same.same(x, y)); }

trait Put<r> { function put(x: r, v: word) returns (()); }

impl Put<slot> {
    function put(x: slot, v: word) returns (()) {
        match (x) {
            case slot(k) { sstore_(k, v); }
        }
    }
}

function putAt<r>(x: r, v: word) returns (()) where r: Put { Put.put(x, v); }

function clear(start: word, count: word) returns (()) {
    let i: word = 0;
    while (nonzero(ltWord(i, count))) {
        sstore_(addWord(start, i), 0);
        i = addWord(i, 1);
    }
}

function checked(comptime value: integer, comptime min: integer, comptime max: integer) returns (word) {
    if (integerLt(value, min)) { fail(0x11); }
    if (integerLt(max, value)) { fail(0x11); }
    return wordFromInteger(value);
}

impl Int<int8> {
    function fromInteger(comptime x: integer) returns (int8) {
        let w: comptime<word> = checked(x, integerSub(0, 128), 127);
        return int8(w);
    }
}

function fail(msg: word) returns (()) { assembly { mstore(0, msg) revert(0, 32) } }

function check(c: bool, msg: word) returns (()) {
    match (c) {
        case true { return; }
        case false { fail(msg); }
    }
}

function relay<f>(g: f, x: word) returns (word) where f: invokable<word, word> { return g(x); }

function unbox<a>(x: box<a>) returns (a) {
    match (x) {
        case box(y) { return y; }
    }
}

function first<a, b>(p: (a, b)) returns (a) {
    match (p) {
        case (x, _) { return x; }
    }
}
