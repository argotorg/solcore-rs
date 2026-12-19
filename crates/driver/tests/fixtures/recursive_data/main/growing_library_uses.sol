pragma solcore;
import { Chain } from @chains.chain;
function inspect(x: Chain<word>) returns (word) {
    assembly {
        mstore(96, 1)
    }
    match (x) {
        case Chain.End(n) {
            return n;
        }
        case Chain.Link(m, _) {
            return m;
        }
    }
}
function main() returns (word) {
    let k: word;
    assembly {
        k := calldataload(0)
    }
    return inspect(Chain.End(k));
}
