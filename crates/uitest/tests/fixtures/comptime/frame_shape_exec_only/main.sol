pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// The frames approve execution only. The shape is refused when the context is
// entered, at compile time.
type ExecOnly = Whole<Then<Proofs, Then<This<Exec>, Body>>>;

contract Account {
    function validate(v: Verify<ExecOnly>) public returns (Grant) {
        return grantAllIf(true);
    }
}
