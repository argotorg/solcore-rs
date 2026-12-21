pragma solcore;

function classify(x: word) returns (word) {
    match (x) {
        case comptime 1 {
            return 7;
        }
        default {
            return 0;
        }
    }
}

// #[scenario("phantom_contract")]
// #[deploy(0x) -> success]
// #[raw(0x, label = "literal pattern in a fieldless generic contract") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract Phantom<t> {
    function main() {
        let value = classify(1);
        assembly {
            mstore(0, value)
            return (0, 32)
        }
    }
}
