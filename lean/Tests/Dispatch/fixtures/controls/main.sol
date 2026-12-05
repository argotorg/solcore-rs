pragma solcore;
import * from std;
import * from std.dispatch;

contract C_D {
    function pay_me() public payable returns (uint256) { return uint256(11); }
    constructor(x: uint256) payable {}
    function other() public returns (uint256) { return uint256(22); }
    fallback() {}
}
