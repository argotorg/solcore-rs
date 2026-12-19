pragma solcore;
import * from std;
import * from std.dispatch;
contract Other { function hidden() returns (word) { return 19; } }
function hidden() returns (word) { return 20; }
contract Forward {
    function main() public returns (word) { return hidden(); }
    function visible() returns (word) { return 18; }
    function hidden() returns (word) { return 23; }
}
