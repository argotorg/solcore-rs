pragma solcore;

function sourceLocal() returns (word) {
    let r: word = 0;
    let x: word = 1;
    assembly { let x := 2 r := x }
    assembly { r := add(r, x) }
    return r;
}

function initializer() returns (word) {
    let r: word = 0;
    assembly { let x := 7 let x := add(x, 2) r := x }
    return r;
}

function priorWrite() returns (word) {
    let r: word = 0;
    assembly { let x := 1 { x := 5 { let x := 9 } } r := x }
    return r;
}

function forScope() returns (word) {
    let r: word = 0;
    assembly { let x := 7 for { let x := x } lt(x, 9) { x := add(x, 1) } { r := add(r, x) } r := add(r, x) }
    return r;
}

function forward() returns (word) {
    let r: word = 0;
    assembly { function f() -> o { o := 1 } { r := f() function f() -> o { o := 2 } } r := add(r, f()) }
    return r;
}

function results() returns (word) {
    let r: word = 0;
    assembly { function a(x) -> r { r := x } function b(x) -> r { r := a(x) } r := b(6) }
    return r;
}

function lexicalCall() returns (word) {
    let r: word = 0;
    assembly { function f() -> o { o := 1 } function g() -> o { o := f() } { function f() -> o { o := 8 } r := g() } }
    return r;
}

function validControl() returns (word) {
    let r: word = 0;
    assembly { function f() -> n { for {} 1 {} { if 1 { n := 4 leave } } } let i := 0 for {} 1 {} { i := add(i, 1) { switch i case 1 { if 1 { continue } } default { break } } } r := add(i, f()) }
    return r;
}

function hiddenKinds() returns (word) {
    let r: word = 0;
    assembly { let x := 1 function g() -> r { function x() -> o { o := 4 } r := x() } r := g() }
    return r;
}

function nestedInitRun() returns (word) {
    let r: word = 0;
    assembly {
        for {
            let i := 0
            for {} lt(i, 2) {
                function next(x) -> o { o := add(x, 1) }
                i := next(i)
            } {
                function note(x) -> o { o := add(x, 1) }
                r := add(r, note(i))
            }
        } lt(i, 4) { i := add(i, 1) } { r := add(r, i) }
    }
    return r;
}
