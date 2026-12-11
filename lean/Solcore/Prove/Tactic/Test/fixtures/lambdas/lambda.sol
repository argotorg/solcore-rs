pragma solcore;

// Lambdas for the tactic tests. A closure is applied through a parameter of function type, which
// the prelude's invokable calls: a closure with a parameter, a closure that returns unit, and a
// captured local, which a closure copies when it is made and again at each call. `around` reads
// its own local after the closure it was passed returns.
import * from std;

function apply1(g: function (word) returns (word), x: word) returns (word) { return g(x); }

function run0(g: function () returns (())) returns (()) { g(); }

function call0(g: function () returns (word)) returns (word) { return g(); }

function addTo(x: word) returns (word) {
    return apply1(lam (y: word) -> word { return addWord(x, y); }, 1);
}

function storeLater(k: word, v: word) returns (word) {
    run0(lam () -> () { sstore_(k, v); });
    return sload_(k);
}

function copyOnCall(x: word) returns (word) {
    let y: word = x;
    let h = lam () -> word { y = addWord(y, 1); return y; };
    let a = call0(h);
    let b = call0(h);
    return addWord(addWord(a, b), y);
}

function around(g: function (word) returns (word), x: word) returns (word) {
    let y: word = addWord(x, 1);
    let r = g(y);
    return addWord(r, y);
}

function aroundAdd(x: word) returns (word) {
    return around(lam (v: word) -> word { return addWord(v, x); }, x);
}
