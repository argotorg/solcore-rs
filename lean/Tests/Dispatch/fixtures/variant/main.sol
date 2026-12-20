pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum E { A(uint256), B(bool) }
contract Variant { function echo(x: E) public returns (E) { return x; } }
