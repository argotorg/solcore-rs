pragma solcore;

import { ABIAttribs, ABIDecode, WordReader, ABIDecoder, ABIEncode as Enc, uint256 } from std;
import * from std.Generic;
import * from std.ABIGeneric;

// Under a renamed `ABIEncode` too, a missing signature dictionary must never fall back to
// structural 0/1 tags.
enum Choice {
    First(uint256),
    Second(uint256)
}

function main() returns (word) {
    return Enc.encodeInto(Choice.First(uint256(7)), 128, 0, 192);
}
