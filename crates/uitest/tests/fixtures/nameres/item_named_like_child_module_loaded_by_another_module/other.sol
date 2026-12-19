pragma solcore;

import main.C;

export { two };

function two() returns (word) {
    return C.f();
}
