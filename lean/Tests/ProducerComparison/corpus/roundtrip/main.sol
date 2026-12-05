pragma solcore;
import {uint8} from std.unsigned;
import {Typedef} from std;
function roundtrip(w: word) returns (word) {
    let b: uint8 = Typedef.abs(w);
    return Typedef.rep(b);
}
