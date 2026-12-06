pragma solcore;

function main() returns (word) {
    let r: word = 0;
    assembly { function g(r) -> o { o := r } r := g(4) }
    return r;
}
