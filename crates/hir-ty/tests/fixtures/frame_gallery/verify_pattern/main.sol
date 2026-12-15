pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A pattern on the constructor of a context in user code.
function scopeOf<s>(v: Verify<s>) returns (word) {
    match (v) {
        case Verify(i, r) {
            return r;
        }
    }
}
