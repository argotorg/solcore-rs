pragma solcore;
import * from std;
import { Contract, Fallback, Method, NonPayable, RunContract, SigString, fallback_default_implementation } from std.dispatch;

contract Pair {
    function f(x: (uint256, uint256)) public {}
}
