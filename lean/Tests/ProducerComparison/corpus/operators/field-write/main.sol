pragma solcore;
import * from std;
struct Cell { n: word; }
function write(x: word) returns (word) {
    let c = Cell(x);
    c.n += x;
    return c.n;
}
