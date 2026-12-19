pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;
enum Row {
    Row(uint256, memory<string>)
}
enum Choice {
    Pair((uint256, uint256)),
    Other(uint256)
}
// #[scenario("nominal")]
// #[deploy(0x) -> success]
// #[raw(0x924bfa7a00000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000026869000000000000000000000000000000000000000000000000000000000000, label = "derived-product") -> success(0x0000000000000000000000000000000000000000000000000000000000000009)]
// #[raw(0x626f5c9c2d3b57dedfada8371bdae932a6881ace0dec34c90dd19fd49b2164124e699e2d00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "derived-tag") -> success(0x2d3b57dedfada8371bdae932a6881ace0dec34c90dd19fd49b2164124e699e2d00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009)]
// #[raw(0x74ea2038, label = "error") -> revert(0x12345678)]
// #[raw(0xfa7d93f3, label = "event") -> success(0x)]
contract UserData {
    function row(x: Row) public returns (uint256) {
        match (x) {
            case Row(n, s) {
                return n + uint256(strlen(s));
            }
        }
    }
    function choice(x: Choice) public returns (Choice) {
        return x;
    }
    function errorWord() public {
        revertWithError(Error(0x12345678));
    }
    function logPair() public {
        assembly {
            mstore(0, 7)
            mstore(32, 9)
            log1(0, 64, 0x1234)
        }
    }
}
