pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// Two handler frames. The shape is refused when the context is
// entered, at compile time.
type TwoHandlers = Whole<Then<This<Exec>, Then<This<Pay>, Body>>>;

contract Account {
    function validate(v: Verify<TwoHandlers>) public returns (Grant) {
        return grantAllIf(true);
    }
}
