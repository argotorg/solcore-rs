pragma solcore;
import * from std;

function main() returns (word) {
    let r: word = 0;
    let x: word = 1; assembly { let x := 2 r := x } r = r + x;
    return r;
}
