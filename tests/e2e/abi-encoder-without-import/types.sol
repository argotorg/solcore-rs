pragma solcore;

import { ABIAttribs, ABIDecode, WordReader, ABIDecoder, uint256, memory, bytes } from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

// The module derives ABI codecs and does not import std's `ABIEncode`. Its types are
// encoded by the encoders derived for them, as under `import * from std`.

export { Pair(*), Choice(*), Named(*) };

enum Pair {
    Pair(uint256, uint256)
}

enum Choice {
    First(uint256),
    Second(uint256)
}

enum Named {
    Named(uint256, memory<bytes>)
}
