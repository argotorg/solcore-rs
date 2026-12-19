pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum Row {
    Row(uint256, ())
}

// A written unit is an empty tuple in a method signature and takes zero bytes.
// #[deploy(0x) -> success]
// #[raw(0x14029f6f0000000000000000000000000000000000000000000000000000000000000007, label = "f((uint256,()))") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
// #[raw(0x53dd74be000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000007, label = "a((uint256,())[])") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract C {
    function f(row: Row) public returns (Row) {
        return row;
    }
    function a(rows: calldata<array<Row>>) public returns (Row) {
        return rows[0];
    }
}
