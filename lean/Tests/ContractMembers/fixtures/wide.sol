pragma solcore;
import * from std;
import * from std.dispatch;
contract Wide {
    preceding: (word, word);
    tail: word = 17;
    function read() returns (word) { return tail; }
}
