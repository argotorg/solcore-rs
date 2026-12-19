pragma solcore;
import * from std;
import * from std.dispatch;
contract C {
    function first(x:word) returns (word) { return later(x); }
    function later(x:word) returns (word) { return x; }
}
