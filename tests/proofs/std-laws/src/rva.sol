pragma solcore;

// A data type with an `RVA` instance, written for this project: std has no `RVA` instance of its
// own, so `rval`'s command (`solcore_rval`) runs here (StdProofsTest/TRval.lean).
import * from std;

export { Box(*) };

enum Box {
    Box(uint256)
}

impl RVA<Box, uint256> {
    function acc(x: Box) returns (uint256) {
        match (x) {
            case Box(v) {
                return v;
            }
        }
    }
}
