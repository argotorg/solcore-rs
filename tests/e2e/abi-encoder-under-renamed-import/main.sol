pragma solcore;

import { ABIAttribs, ABIDecode, WordReader, ABIDecoder, ABIEncode as Enc, uint256, memory, bytes, Proxy, string } from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

// The module derives ABI codecs and sees std's `ABIEncode` only as `Enc`. Its types are
// encoded by the encoders derived for them, as under `import * from std`.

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

// #[scenario("abi_encoder_under_renamed_import")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0x901717d1, label = "one() -> Pair(3, 4): one static tuple of two words") -> success(0x00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000004)]
// #[raw(0x5fdf05d7, label = "two() -> Choice.Second(6): the tag keccak256(\"Second(uint256)\") and the field") -> success(0x3c23b65b9c7c76e50799666ccdaac3876fb62ace725b91b19545919d5966bf770000000000000000000000000000000000000000000000000000000000000006)]
// #[raw(0xb56fe07a0000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002beef000000000000000000000000000000000000000000000000000000000000, label = "three(Named(5, 0xbeef)): a dynamic tuple, returned as it came") -> success(0x0000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002beef000000000000000000000000000000000000000000000000000000000000)]
contract C {
    constructor() {}

    function one() public returns (Pair) {
        return Pair(3, 4);
    }

    function two() public returns (Choice) {
        return Choice.Second(6);
    }

    function three(value: Named) public returns (Named) {
        return value;
    }
}
