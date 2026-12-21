pragma solcore;

trait Add<a> {
    function add(l: a, r: a) returns (a);
}

struct V {
    n: word;
}
struct Both {
    v: V;
    w: word;
}

impl Add<V> {
    function add(l: V, r: V) returns (V) {
        return r;
    }
}
impl Add<word> {
    function add(l: word, r: word) returns (word) {
        return 99;
    }
}

function compare(n: word) returns ((word, word, word, word)) {
    let v = V(1);
    let w: word = 1;
    let pair = Both(v, w);
    let z = V(n);
    v += z;
    pair.v += z;
    w += n;
    pair.w += n;
    return (v.n, pair.v.n, w, pair.w);
}

// #[scenario("value_struct_member_write_operators")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0x0000000000000000000000000000000000000000000000000000000000000007, label = "local and field at V, then local and field at word") -> success(0x0000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000000000000000000000000000000000000063)]
contract Entry {
    function main() returns (word) {
        assembly {
            mstore(0x40, memoryguard(0x80))
        }
        let n: word;
        assembly {
            n := calldataload(0)
        }
        match (compare(n)) {
            case (a, b, c, d) {
                assembly {
                    mstore(0, a)
                    mstore(32, b)
                    mstore(64, c)
                    mstore(96, d)
                    return (0, 128)
                }
                return a;
            }
        }
    }
}
