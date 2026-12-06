pragma solcore;
import * from std;
import * from std.dispatch;
contract Args {
    constructor(a: word, b: word, c: word) payable {
        assembly { sstore(a, b) sstore(42, c) }
    }
}
