pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// the verifier of a claim comes from input. The constructor of
// `Claim` is not exported, so a claim cannot be made from an address.
function fromInput<c>(tx: c, verifier: address, key: bytes32) returns (bool) where c: TxView {
    return TxView.hasClaim(tx, Claim(verifier, key, Msg.SigHash));
}
