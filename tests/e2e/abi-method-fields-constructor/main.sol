pragma solcore;
import * from std;
import * from std.Generic;
import * from std.ABIGeneric;

enum Row {
    Row(uint256, ())
}

// #[deploy(0x0000000000000000000000000000000000000000000000000000000000000007) -> success]
// #[raw(0x, label = "constructor decoded Row") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract C {
    saved: uint256;
    constructor(row: Row) {
        match (row) {
            case Row(n, _) {
                saved = n;
            }
        }
    }
    function main() {
        let n = Typedef.rep(saved);
        assembly {
            mstore(0, n)
            return (0, 32)
        }
    }
}
