pragma solcore;
import * from std;
import * from std.dispatch;
contract C {
    function earlier() public {}
    function main() public {}
    fallback() payable {}
    function later() public {}
}
