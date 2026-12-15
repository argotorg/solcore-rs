pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// zero stands for the signature hash. A claim message is a `Msg`.
function zeroMessage<c>(tx: c, keyHash: SphincsKey) returns (bool) where c: TxView {
    return proves(tx, @LeanSphincs, keyHash, 0);
}
