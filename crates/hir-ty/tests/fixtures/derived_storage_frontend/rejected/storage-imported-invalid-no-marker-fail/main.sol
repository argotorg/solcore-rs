pragma solcore;

import * from std;
import * from std.dispatch;
import { Wrapper } from types;

// Wrapper's module cannot derive storage access for a whole mapping.
// This field needs the missing reader even without the derivation marker.
contract C {
    value: Wrapper;

    constructor() {}
}
