pragma solcore;

enum mapping<k, v> {
    mapping(word)
}

// #[scenario("legacy_whole_mapping")]
// #[deploy(0x) -> success]
// #[raw(0x, label = "load a whole mapping") -> revert(0x6e128399)]
// #[raw(0x01, label = "store a whole mapping") -> revert(0x6e128399)]
contract Bare {
    m: mapping(word => word);

    function main() {
        let size: word;
        assembly {
            size := calldatasize()
        }
        match (size) {
            case 0 {
                let value = m;
            }
            default {
                m = mapping(3);
            }
        }
    }
}
