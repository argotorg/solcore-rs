pragma solcore;
import * from std;
function update(a:word[], i:word) { a[i] += 1; }

// The element read back after the update of a memory array built here.
function observed() returns (word) {
    let a: word[] = new word[](2);
    a[1] = 5;
    update(a, 1);
    return a[1];
}
