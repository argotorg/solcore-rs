pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// Actions before validation. The shape is refused when the context is
// entered, at compile time.
type ActionsFirst = Whole<Then<Body, This<ExecPay>>>;

contract Account {
    function validate(v: Verify<ActionsFirst>) public returns (Grant) {
        return grantAllIf(true);
    }
}
