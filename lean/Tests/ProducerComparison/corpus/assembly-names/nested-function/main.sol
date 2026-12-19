pragma solcore;

function main() returns (word) {
    let r: word = 0;
    assembly { function f() -> o { o := 1 } { function f() -> o { o := 2 } r := f() } }
    return r;
}
