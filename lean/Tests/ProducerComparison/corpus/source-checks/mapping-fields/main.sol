pragma solcore;
import * from std;
import * from std.dispatch;
contract Accounts {
    other: mapping(uint256 => uint256);
    allowance: mapping(uint256 => mapping(uint256 => uint256));
    balance: mapping(uint256 => uint256);
    function replace() { balance = other; }
    function inner(k: uint256) { allowance[k] = other; }
    function set(k: uint256, v: uint256) { balance[k] = v; }
    function ref() returns (storage<mapping(uint256 => uint256)>) { return other; }
    function shadow(balance: word) { balance = 1; }
    function localHandle() { let t = other; t = balance; }
}
