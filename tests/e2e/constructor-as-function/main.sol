pragma solcore;

import * from std;
import * from std.dispatch;
import { int8 as I8 } from std.signed;
import * as U from std.unsigned;

enum PairChoice {
    Left(word, word),
    Right(word, word)
}

contract Constructors {
    // #[(true, 2, 5) -> 2]
    // #[(false, 2, 5) -> 5]
    function choose(left: bool, a: uint256, b: uint256) public returns (uint256) {
        let make: function (word, word) returns (PairChoice) = left ? PairChoice.Left : PairChoice.Right;
        let wrap: function (word) returns (uint256) = uint256;
        match (make(Typedef.rep(a), Typedef.rep(b))) {
            case PairChoice.Left(x, _) {
                return wrap(x);
            }
            case PairChoice.Right(_, y) {
                match (wrap(y)) {
                    case uint256(w) {
                        return uint256(w);
                    }
                }
            }
        }
    }

    // #[(255) -> 255]
    // #[(256) -> revert(0x6cc54a63)]
    function qualified(raw: uint256) public returns (uint256) {
        let make: function (word) returns (U.uint8) = U.uint8;
        return uint256(Typedef.rep(make(Typedef.rep(raw))));
    }

    // #[(127) -> 127]
    // #[(128) -> revert(0x6cc54a63)]
    function renamed(raw: uint256) public returns (uint256) {
        return uint256(Typedef.rep(I8(Typedef.rep(raw))));
    }
}
