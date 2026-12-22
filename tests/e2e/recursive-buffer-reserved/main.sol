pragma solcore;

import * from std;
import * from std.dispatch;

function write_word(p: word, v: word) returns (()) {
    assembly {
        mstore(p, v)
    }
}

// Writes n, n - 1, ..., 1 as words from `target` on. Returns their sum plus, for each call, the sum of
// the other arguments, which stay alive across the nested call.
function fill(n: word, target: word, a1: word, a2: word, a3: word, a4: word, a5: word, a6: word, a7: word, a8: word, a9: word, a10: word, a11: word, a12: word, a13: word, a14: word) returns (word) {
    if (n < 1) {
        return 0;
    }
    write_word(target, n);
    let rest: word = fill(n - 1, target + 32, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
    return rest + n + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14;
}

contract C {
    // #[() -> 213]
    function run() public returns (uint256) {
        return uint256(fill(2, allocate_memory(64), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14));
    }
}
