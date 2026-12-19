pragma solcore;

function main() returns (word) {
    let r: word = 0;
    assembly { let r := 3 }
    return r;
}
