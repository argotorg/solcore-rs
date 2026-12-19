pragma solcore;

function main() returns (word) {
    let r: word = 0;
    assembly { let x := 1 { let x := 2 r := x } }
    return r;
}
