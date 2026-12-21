pragma solcore;
import * from std;

// Constructor ABI metadata is available with only the constructor codecs in scope.
// #[deploy(0x0000000000000000000000000000000000000000000000000000000000000007) -> success]
// #[raw(0x, label = "constructor suffix") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract C {
    constructor(p: (uint256, ())) {
        match (p) {
            case (uint256(n), _) {
                assembly {
                    sstore(0, n)
                }
            }
        }
    }
    function main() {
        assembly {
            mstore(0, sload(0))
            return (0, 32)
        }
    }
}
