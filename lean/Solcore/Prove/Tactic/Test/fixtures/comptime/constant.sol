pragma solcore;

// Literals at program types whose `fromInteger` the compiler evaluates at compile time, or does
// not. `Pure`'s runs an assembly block of single-name assignments over the compile-time opcodes;
// `Sload`'s reads storage, `Loop`'s runs a source loop and `YulLet`'s declares an assembly
// variable, none of which the compiler evaluates. No contract reaches these functions, so the
// compiler checks none of them and writes them all; the loader leaves out each body whose
// literal or label has no compile-time value. `orNine` has a literal at its type parameter, which
// runs `fromInteger` at run time through the caller's dictionary.
import * from std;

enum Pure { Pure(word) }
impl Int<Pure> {
    function fromInteger(comptime x: integer) returns (Pure) {
        let w: word = 5;
        assembly { w := add(w, 1) }
        return Pure(w);
    }
}

enum Sload { Sload(word) }
impl Int<Sload> {
    function fromInteger(comptime x: integer) returns (Sload) {
        let w: word = 5;
        assembly { w := sload(0) }
        return Sload(w);
    }
}

enum Loop { Loop(word) }
impl Int<Loop> {
    function fromInteger(comptime x: integer) returns (Loop) {
        let w: word = 5;
        let i: word = 0;
        while (nonzero(ltWord(i, 3))) { i = addWord(i, 1); }
        w = i;
        return Loop(w);
    }
}

enum YulLet { YulLet(word) }
impl Int<YulLet> {
    function fromInteger(comptime x: integer) returns (YulLet) {
        let w: word = 5;
        assembly { let z := 1 w := add(w, z) }
        return YulLet(w);
    }
}

function pureLiteral() returns (word) {
    let s: Pure = 1;
    match (s) { case Pure.Pure(w) { return w; } }
}

function pureLabel(s: Pure) returns (word) {
    match (s) {
        case 1 { return 1; }
        default { return 0; }
    }
}

function sloadLiteral() returns (word) {
    let s: Sload = 1;
    match (s) { case Sload.Sload(w) { return w; } }
}

function sloadLabel(s: Sload) returns (word) {
    match (s) {
        case 1 { return 1; }
        default { return 0; }
    }
}

function loopLiteral() returns (word) {
    let s: Loop = 1;
    match (s) { case Loop.Loop(w) { return w; } }
}

function loopLabel(s: Loop) returns (word) {
    match (s) {
        case 1 { return 1; }
        default { return 0; }
    }
}

function yulLetLiteral() returns (word) {
    let s: YulLet = 1;
    match (s) { case YulLet.YulLet(w) { return w; } }
}

function orNine<t>(c: bool, a: t) returns (t) where t: Int {
    return c ? a : 9;
}

function orNineInt8(c: bool, a: int8) returns (int8) {
    return orNine(c, a);
}
