pragma solcore;

enum Box {
    Box(word)
}

// #[scenario("legacy_slot")]
// #[deploy(0x) -> success]
// #[raw(0x, label = "field ordinal and stored value") -> success(0x0000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000b)]
contract Bare {
    first: word;
    x: word = 17;
    box: Box = Box(11);

    function main() {
        let value = x;
        match (box) {
            case Box(raw) {
                assembly {
                    mstore(0, value)
                    mstore(32, raw)
                    return (0, 64)
                }
            }
        }
    }
}
