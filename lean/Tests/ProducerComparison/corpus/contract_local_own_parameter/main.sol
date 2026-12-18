pragma solcore;

//~ layout: finite
contract Box<t> {
    enum Opt<u> {
        None,
        Some(u)
    }

    function get(o: Opt<word>) returns (word) {
        match (o) {
            case .Some(x) {
                return x;
            }
            case .None {
                return 0;
            }
        }
    }

    function main() {
        let n: word;
        assembly {
            n := calldataload(0)
        }
        let v = get(Opt.Some(n));
        assembly {
            mstore(0, v)
            return (0, 32)
        }
    }
}
