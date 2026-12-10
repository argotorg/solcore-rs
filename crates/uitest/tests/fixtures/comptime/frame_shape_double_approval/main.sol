pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// Payment is approved twice. The shape is refused when the context is
// entered, at compile time.
type DoubleApproval = Whole<Then<Proofs, Then<This<ExecPay>, Then<Payer, Body>>>>;

contract Account {
    function validate(v: Verify<DoubleApproval>) public returns (Grant) {
        return grantAllIf(true);
    }
}
