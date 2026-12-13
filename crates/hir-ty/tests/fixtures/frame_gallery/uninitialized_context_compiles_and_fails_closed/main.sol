pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// The uninitialised Verify is zero. proves opens it through frameOf and
// reverts NotInFrame() before HASCLAIM, as checked by the frame entry E2E test.
function forged(keyHash: SphincsKey) returns (bool) {
    let v: Verify<SelfPaid>;
    return proves(v, @LeanSphincs, keyHash, Msg.SigHash);
}

function useSelf(s: SelfCall) returns (bool) {
    return true;
}

function defaultSelf() returns (bool) {
    let s: SelfCall;
    return useSelf(s);
}
