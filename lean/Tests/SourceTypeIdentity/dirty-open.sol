// Open producer comparison. At roundtrip(256) the SAIL document returns 256
// and the compiler-profile native evaluator raises dirtyHigherBitsForInteger.
// Neither observation is an acceptance oracle.
pragma solcore;
import {uint8} from std.unsigned;
import {Typedef} from std;
function roundtrip(w: word) returns (word) {
    let b: uint8 = Typedef.abs(w);
    return Typedef.rep(b);
}
