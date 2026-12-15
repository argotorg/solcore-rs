pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A claim made in user code by the qualified constructor, with a verifier of
// the caller's choice. The constructor of `Claim` is not exported.
function forgeClaim(verifier: address, key: bytes32) returns (Claim) {
    return Claim.Claim(verifier, key, Msg.SigHash);
}
