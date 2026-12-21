pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;

import { Generic as G } from std.Generic;
import { ABIDeriving as Derive } from std.ABIGeneric;

contract C<t> {
    enum Local<a> {
        Local(a)
    }
}
