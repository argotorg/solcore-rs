pragma solcore;
import * from std;
import * from std.dispatch;
// #[scenario("homonym")]
// #[deploy(0x) -> success]
// #[raw(0xd436297800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "method-homonym") -> success(0x0000000000000000000000000000000000000000000000000000000000000010)]
contract C {
    function tupleFields(x: TupleValue<(uint256, uint256)>) returns (uint256, uint256) {
        return (99, 99);
    }
    function f(x: (uint256, uint256)) public returns (uint256) {
        match (x) {
            case (a, b) {
                return a + b;
            }
        }
    }
}
