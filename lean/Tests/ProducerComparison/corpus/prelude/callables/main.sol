pragma solcore;

import { uint256, Proxy, string } from std;
import * from std.dispatch;
import { Binary, Unary } from lib;

function last9(a: word, b: word, c: word, d: word, e: word, f: word, g: word, h: word, i: word) returns (word) {
    return i;
}

function value9() returns (word) {
    let handle = last9;
    return handle(1, 2, 3, 4, 5, 6, 7, 8, 9);
}

function captured9(capture: word) returns (word) {
    let handle: function(word, word, word, word, word, word, word, word, word) returns (word) =
        lam(a: word, b: word, c: word, d: word, e: word, f: word, g: word, h: word, i: word) -> word { return capture; };
    return handle(1, 2, 3, 4, 5, 6, 7, 8, 9);
}

function last12(a: word, b: word, c: word, d: word, e: word, f: word, g: word, h: word, i: word, j: word, k: word, l: word) returns (word) {
    return l;
}

function value12() returns (word) {
    let handle = last12;
    return handle(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);
}

function captured12(capture: word) returns (word) {
    let handle: function(word, word, word, word, word, word, word, word, word, word, word, word) returns (word) =
        lam(a: word, b: word, c: word, d: word, e: word, f: word, g: word, h: word, i: word, j: word, k: word, l: word) -> word { return capture; };
    return handle(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);
}

// Calls through type aliases: a parametrised alias, an imported alias, a local alias in a
// `let` annotation and an enum field of an imported alias type.
type Generic(a) = function (a) returns (a);
type Pred2 = function (word) returns (bool);
enum Wrap { Mk(Unary) }

function viaGeneric(g: Generic<word>, x: word) returns (word) { return g(x); }
function viaImport(g: Binary, x: word) returns (word) { return g(x, x); }
function viaLocal(x: word) returns (bool) {
    let k: Pred2 = lam (y: word) -> bool { return true; };
    return k(x);
}
function viaWrap(w: Wrap, x: word) returns (word) {
    match (w) {
        case Wrap.Mk(f) { return f(x); }
    }
}

function second(a: word, b: word) returns (word) {
    return b;
}

function aliasGeneric(x: word) returns (word) {
    return viaGeneric(lam (y: word) -> word { return 6; }, x);
}

function aliasImport(x: word) returns (word) {
    return viaImport(second, x);
}

function aliasWrap(x: word) returns (word) {
    return viaWrap(Wrap.Mk(lam (y: word) -> word { return 8; }), x);
}

contract Many {
    // #[() -> 9]
    function firstValue() public returns (uint256) { return uint256(value9()); }
    // #[() -> 12]
    function secondValue() public returns (uint256) { return uint256(value12()); }
    // #[() -> 41]
    function firstClosure() public returns (uint256) { return uint256(captured9(41)); }
    // #[() -> 42]
    function secondClosure() public returns (uint256) { return uint256(captured12(42)); }
    // #[(1,2,3,4,5,6,7,8,9) -> 9]
    function public9(a: uint256, b: uint256, c: uint256, d: uint256, e: uint256, f: uint256, g: uint256, h: uint256, i: uint256) public returns (uint256) { return i; }
    // #[(1,2,3,4,5,6,7,8,9,10,11,12) -> 12]
    function public12(a: uint256, b: uint256, c: uint256, d: uint256, e: uint256, f: uint256, g: uint256, h: uint256, i: uint256, j: uint256, k: uint256, l: uint256) public returns (uint256) { return l; }
}
