pragma solcore;

// return-word: 2
function main() returns (word) {
    let r: word;
    assembly {
        let x := 1
        let x := 2
        r := x
    }
    return r;
}
