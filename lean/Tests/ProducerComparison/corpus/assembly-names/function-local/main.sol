pragma solcore;

function main() returns (word) {
    let r: word = 0;
    assembly { let x := 1 function g() -> o { let x := 5 o := x } r := add(x, g()) }
    return r;
}
