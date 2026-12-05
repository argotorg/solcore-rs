pragma solcore;
import * from std;
function capturedDead() {
    let x: word;
    let f = lam () {
        assembly { stop() }
        x = 1;
    };
}
function lambdaParameter() {
    let x: word;
    let f = lam (x: word) -> word { return x; };
}
function arms(v: word) returns (word) {
    let x: word;
    assembly {
        switch v case 0 { revert(0, 0) } default { x := v }
    }
    return x;
}
function siblings() {
    assembly {
        { function f() -> x {} pop(f()) }
        { function f() {} f() }
    }
}
function sourceLoop(c: bool) {
    for (;c;) { assembly { break } }
}
function finalValue() { assembly { 1 } }
function grouped() returns (word) { let x: word; ((x)) = 1; return x; }
function invert() returns (word) { let x: word; x ~=; return x; }
function header() { for (let x: comptime<word>; true;) { break; } }
function lambdaLocal() { let f = lam () { let y: comptime<word>; }; }
