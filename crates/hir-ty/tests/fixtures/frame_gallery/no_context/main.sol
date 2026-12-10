pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// a frame is read where no frame context is provided.
function ownerSigned<c>(tx: c, pk: SphincsKey) returns (bool) where c: TxView {
    return proves(tx, @LeanSphincs, pk, Msg.SigHash);
}

contract Account {
    pk: bytes32;

    function peek() public returns (bool) {
        return ownerSigned((), SphincsKey(pk));
    }
}
