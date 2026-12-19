pragma solcore;

import util;

function f() returns (word) {
    return 1;
}

export { *, * };
export { util.*, util.* };
export util.{ *, * };
