pragma solcore;

function sourceBreak(c: bool) { while (c) { assembly { break } } }
function sourceContinue(c: bool) { for (; c;) { assembly { continue } } }
function outsideLeave() { assembly { function f() { leave } { leave } } }
function uncaptured() { assembly { let n := 1 function a() { function n() {} n() } } }
function hoisted() { assembly { { let f := 1 } { let f := 2 } function f() {} } }
function nestedInit() { assembly { for { for {} 0 {} { function g() {} } } 0 {} {} } }
function longSymbol() { assembly { pop(datasize("123456789012345678901234567890123")) } }
function maxWord() { assembly { pop(memoryguard(0x80)) pop(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) } }
function strings(n: word) { assembly { switch n case "A" {} case 0x41 {} let s := "123456789012345678901234567890é" } }
function deadString() { assembly { stop() let s := "123456789012345678901234567890123" } }
function noTarget() { assembly { for {} 1 {} { function g() { break } } } }
function validTargets() { assembly { function g() { for { leave } 0 { leave } { if 1 { leave } } } for { for {} 1 {} { break } } 0 { for {} 1 {} { continue } } {} } }
function leaveRead(n: word) returns (word) {
    let x: word;
    assembly { switch n case 0 { leave } default { x := n } }
    return x;
}
function repeatedParams() { assembly { function f(a, a) {} } }
function repeatedResults() { assembly { function f() -> a, a {} } }
function repeatedParamResult() { assembly { function f(a) -> a {} } }
function repeatedLet() { assembly { function pair() -> a, b {} let x, x := pair() } }
function sameKind(n: word) returns (word) {
    let n: word = n;
    assembly {
        function f(n) -> o { let n := n o := n }
        function g(n) -> o { o := f(n) }
        n := g(n)
    }
    return n;
}
function bareBreak() { assembly { break } }
function bareContinue() { assembly { continue } }
function patternName(n: word) { match (n) { case key { assembly { function key() {} } } } }
function lambdaName() { let f = lam (key: word) -> word { assembly { function key() {} } return key; }; }
