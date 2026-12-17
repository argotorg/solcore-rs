pragma solcore;

import { uint256 } from std;
import { SigString as Tags } from std.dispatch;
import { G as Rep, Codecs as Derive } from traits;

export { S2(*) };

// The codecs use std's traits even though none of their names are imported.
enum S2 {
    P(uint256),
    Q(uint256)
}
